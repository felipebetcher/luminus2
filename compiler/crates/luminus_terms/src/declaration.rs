//! What a block declares of a member: its declaration and how it gives
//! its value, the binders of a function and their kinds, the class of a
//! type, and what the block states of a member beside its terms.
//!
//! tidy(costless): types: what a block declares and states of a member, each read in O(1)

use crate::handles::{ConstructorNumber, Member, Target, Term};
use crate::known::{Known, TagWidth};
use luminus_structures::Name;

/// A class, as a mark writes it before a type or before `Type`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Class {
    Free,
    Linear,
    Tracked,
    Ghost,
    Proposition,
}

/// How the values of a declared former hold the argument of one of its
/// binders, and so how the walk of a type reads that argument
/// (`language/theory.md`, What a type is made of). The polarity of
/// Agda's `POLARITY`: `Contained` and `Positive` are its strictly positive
/// `++`, and there is no non-strict `+`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Polarity {
    /// No reading is known: the binder of a declared former that its
    /// declaration does not name, and any other binder.
    Mixed,
    /// As a field holds its type: the values contain values of it.
    Contained,
    /// As a function type holds its result.
    Positive,
    /// As a function type holds a binder.
    Negative,
    /// No value holds one.
    Unused,
}

impl Polarity {
    const ALL: [Self; 5] = [
        Self::Mixed,
        Self::Contained,
        Self::Positive,
        Self::Negative,
        Self::Unused,
    ];
}

/// The polarity of each binder of a declared former, by its position,
/// three bits each. A binder not stated is `Mixed`, so a declaration that
/// states none holds zero.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Polarities(pub(crate) u64);

impl Polarities {
    /// Every binder mixed.
    pub const MIXED: Self = Self(0);
    /// The binders a polarity can be stated of: those at a position below
    /// this.
    // tidy(constant): a bound: the binders of a declared former a polarity can be stated of, three
    // bits each in one word; naming one past it is LUS1015
    const BINDERS: u32 = 21;

    /// The polarity of the binder at `position`.
    #[must_use]
    // tidy(decides head_kind_decoded): the one decoder of the polarity of a binder of a declared
    // former
    pub fn of(self, position: u32) -> Polarity {
        if position >= Self::BINDERS {
            return Polarity::Mixed;
        }
        Polarity::ALL[((self.0 >> (3 * position)) & 0b111) as usize]
    }

    /// These, with the binder at `position` stated `polarity`; none past
    /// the binders a polarity can be stated of.
    #[must_use]
    pub fn with(self, position: u32, polarity: Polarity) -> Option<Self> {
        if position >= Self::BINDERS {
            return None;
        }
        let bits = polarity as u64;
        let shift = 3 * position;
        Some(Self((self.0 & !(0b111 << shift)) | (bits << shift)))
    }
}

/// The kind of a function and of its type: where its body runs.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    Runs,
    Erased,
    Tracked,
    /// A function the checker runs, whose result is written `constant
    /// U` (`language/values.md`, Functions the checker runs): its body
    /// runs in the checker at each call, with the checker's memory, and
    /// is no code of the program.
    Checked,
}

/// The kind of a function or of its type as a term holds it. A builder
/// may hold a kind that is not found yet: the kind of a function type
/// that states none rests on the classes of its binders and of its
/// result, which may wait on an unknown or on a `type` of the block
/// that lacks constructors. An unknown stands for it until then, and a
/// function written with no kind against such a type holds the same
/// one. A frozen block's unknown has no value, so its terms each state
/// a kind.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kinded<U> {
    Is(Kind),
    Waits(U),
}

impl<U> Kinded<U> {
    /// The same kind for a reader to whom an unknown is a `V`.
    pub(crate) fn with_unknown<V>(self, change: impl FnOnce(U) -> V) -> Kinded<V> {
        match self {
            Self::Is(kind) => Kinded::Is(kind),
            Self::Waits(unknown) => Kinded::Waits(change(unknown)),
        }
    }
}

impl<U> From<Kind> for Kinded<U> {
    fn from(kind: Kind) -> Self {
        Self::Is(kind)
    }
}

/// What a call that leaves a binder out gets for it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Default {
    /// Nothing: the binder is written at each call.
    Written,
    /// What the checker finds, `= _`.
    Found,
    /// A term under the earlier binders, `= e`.
    Given(Term),
}

/// A binder of a function or of a function type. Its type and its default
/// stand under the binders before it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Binder {
    pub type_: Term,
    pub name: Option<Name>,
    pub mark: Option<Class>,
    /// Whether its type is written `constant T`: a key of a function
    /// that runs, given at each call a value the checker computes
    /// (`language/values.md`, Constants and keys).
    pub constant: bool,
    pub default: Default,
}

/// Whether a definition is an action (`language/theory.md`, rule 6 of
/// Rules): its type takes or gives a value used once, or its body, where
/// it runs, mentions an action.
///
/// The actions of a block are the least set closed under that rule, and
/// the rank is what shows it: a definition of rank `r` has a reason of
/// its own, or mentions where it runs an action of its block of a rank
/// below `r`. So no definition is an action through itself around a
/// cycle, and whoever checks a block reads one rank for each mention.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Acts {
    #[default]
    No,
    Yes {
        rank: std::num::NonZeroU32,
    },
}

impl Acts {
    #[must_use]
    pub fn is_action(self) -> bool {
        matches!(self, Self::Yes { .. })
    }
}

/// One place of the list a definition is seen to end by
/// (`language/syntax.md`, Termination).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Measure {
    /// The parameter of that position, counted from zero: a call passes
    /// the parameter itself, or a piece of it.
    Parameter(u32),
    /// A number: a call goes to the same number or to a lower one.
    Rank(u32),
}

/// How a definition ends: when the cycle of calls it belongs to was
/// whole, on the clock of its block, and the list each call of its cycle
/// goes down by, in lexicographic order. Whoever writes the block states
/// it, and the rules check each call against it with no search.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Termination {
    /// The position at which the body of the definition, and the bodies
    /// of all it mentions, were written and seen to end. The definitions
    /// of one cycle have one; a definition unfolds, inside its block,
    /// only at a later position.
    pub closed: u32,
    pub order: Box<[Measure]>,
    /// Where its value, or the result of the function it is, holds what
    /// may not end (`language/syntax.md`, Termination, In a record). It
    /// may not end itself where they reach its whole value: such a
    /// definition never unfolds. Stated of one that ends, they only keep
    /// it from unfolding and refuse more of what reads it; the rules
    /// check that what its body holds is stated.
    pub holds: Box<[Holds]>,
}

impl Termination {
    /// The same statement with each member its places name renamed.
    #[must_use]
    fn renamed(&self, target: &mut impl FnMut(Target) -> Target) -> Self {
        let Self {
            closed,
            order,
            holds,
        } = self;
        Self {
            closed: *closed,
            order: order.clone(),
            holds: holds.iter().map(|place| place.renamed(target)).collect(),
        }
    }
}

/// What a block states of a member beside its terms, which the rules
/// check: whether it is an action, how it ends, the name of the
/// language it is, whether it gives a proof, and whether a declared
/// member's result names no value at any arguments; the `n` of
/// `budget(n)` it is checked within, which the rules read and need not
/// check, since a budget only refuses; and whether it unfolds only on
/// closed arguments (`#[unfolds_only_when_closed]`), which only holds a
/// definition back and so needs no check either. It names members by
/// the imports of its block, so a copy into another block goes through
/// `renamed`, which takes each table apart whole: a table added here,
/// or a member named in one, does not compile until the copy renames
/// it.
///
/// A former states the indices it declares logs (`#[log(binder =
/// monoid)]`, `language/syntax.md`, Where paths meet), each with the
/// member its monoid is, which no rule reads: only whoever
/// writes a block reads a log, to find the entries of one, and the
/// proof it writes of them from the monoid's laws is a term the rules
/// type, so a log that is wrong is refused there and accepts nothing.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Stated {
    pub(crate) acts: Acts,
    pub(crate) termination: Option<Termination>,
    pub(crate) known: Option<Known>,
    pub(crate) gives_proof: bool,
    pub(crate) budget: Option<std::num::NonZeroU64>,
    pub(crate) only_when_closed: bool,
    pub(crate) names_no_value: bool,
    pub logs: Box<[Log]>,
}

/// An index a former declares a log: the position of its binder among
/// the former's, and the member that is its monoid, a function of the
/// binders up to it to the `Monoid` of the prelude at the binder's type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Log {
    pub binder: u32,
    pub monoid: Target,
}

impl Stated {
    /// The same statements with each member they name renamed.
    #[must_use]
    pub(crate) fn renamed(&self, target: &mut impl FnMut(Target) -> Target) -> Self {
        let Self {
            acts,
            termination,
            known,
            gives_proof,
            budget,
            only_when_closed,
            names_no_value,
            logs,
        } = self;
        Self {
            acts: *acts,
            termination: termination
                .as_ref()
                .map(|termination| termination.renamed(target)),
            known: known.map(|known| known.renamed(target)),
            gives_proof: *gives_proof,
            budget: *budget,
            only_when_closed: *only_when_closed,
            names_no_value: *names_no_value,
            logs: logs
                .iter()
                .map(|log| Log {
                    binder: log.binder,
                    monoid: target(log.monoid),
                })
                .collect(),
        }
    }
}

/// A definition of a cycle that closes, the list it goes down by, and the
/// places it holds what may not end (`TermBuilder::close_cycle`).
pub type Ending<'a> = (Member, &'a [Measure], Box<[Holds]>);

/// A place a definition's value holds what may not end: at the field
/// path `at`, the whole subtree below it, or what another definition
/// holds below a path of its own. So the paths a definition holds are a
/// regular set, written as a grammar whose words are fields: a
/// recursion that nests a record in a field of itself holds `a.a.b` as
/// `at = [a]` through itself, with no bound on the depth.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Holds {
    /// The fields, each counted from the first field of its constructor
    /// or tuple.
    pub at: Box<[u32]>,
    /// None: everything below `at`. Some: what that definition's value,
    /// or its function's result, holds below that path. A path that is
    /// not empty names a definition whose cycle was whole before this
    /// one's, so reading the grammar never makes a path longer around a
    /// cycle.
    pub through: Option<(Target, Box<[u32]>)>,
}

impl Holds {
    /// The same place with the member it reads through renamed.
    #[must_use]
    fn renamed(&self, target: &mut impl FnMut(Target) -> Target) -> Self {
        let Self { at, through } = self;
        Self {
            at: at.clone(),
            through: through
                .as_ref()
                .map(|(member, from)| (target(*member), from.clone())),
        }
    }
}

/// Where a member was written, on the clock of its block: the position
/// of its type and, for a definition, of its body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Written {
    pub(crate) declared: u32,
    pub defined: u32,
}

/// How a member gives its value (`Declaration::giving`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Giving {
    /// A definition, its body written or not yet: a call of it unfolds
    /// once the body is there.
    Body,
    /// An `external`: a call of it is the C function's.
    External,
    /// A cell of static memory.
    StaticCell,
    /// A `type` or one of its constructors: two calls of two such are
    /// never one.
    Data,
}

/// That a definition failed and its error was said, as rustc's
/// `ErrorGuaranteed` says an error was emitted: made only where a member
/// is failed (`TermBuilder::fail`), so a value stuck on such a member
/// rests on an error already said, and what reads it says none of its
/// own (`language/errors.md`, What a run reports). Zero-sized.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Failed(pub(crate) ());

/// What a member of a block is. Each term is closed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
// tidy(asked_whole): a question of `Declaration`
pub enum Declaration {
    /// A definition whose body is not written yet: it is mentioned by its
    /// type and does not unfold. Only a builder holds one.
    Declared {
        type_: Term,
    },
    Definition {
        type_: Term,
        body: Term,
    },
    External {
        type_: Term,
        /// How the name holds its value, where the declaration writes a
        /// mark before its type, as a binder does
        /// (`language/syntax.md`, Declared values).
        mark: Option<Class>,
        /// How many binders of its function type stand before `...`,
        /// where the declaration writes one: a C function that takes
        /// more arguments than it names (`language/compilation.md`,
        /// Declared functions). Only the C boundary reads it
        /// (`luminus_rules`, `crossing.rs`).
        variadic: Option<u32>,
        /// How its values hold the argument of each binder, where it
        /// gives a sort and its declaration states some
        /// (`#[polarity(...)]`). It is trusted, as the declaration is.
        polarities: Polarities,
        /// The binder whose value is the level the former reaches, where
        /// its declaration names one (`#[depth(binder)]`,
        /// `language/proofs.md`, Depth): a `Natural`, or the bound of a
        /// mask. Trusted as the polarities are.
        depth: Option<u8>,
        /// Whether it is a machine operation on values, which reads and
        /// writes no memory (`#[operation_on_values]`,
        /// `language/syntax.md`, Attributes). Where it is, its type takes
        /// and gives no value used once, which the attribute's place
        /// asks; that it touches no memory is trusted as the polarities
        /// are.
        on_values: bool,
        /// Where it is a definition that failed, assumed at its type: the
        /// evidence that its error was said, which whoever reads its
        /// value takes in place of a message of its own (`Failed`).
        failed: Option<Failed>,
    },
    /// A cell of static memory (`language/values.md`, `memory.static`):
    /// a value of its type, `Pointer(A)`, that does not unfold, the
    /// address the linker gives. `call` is the call of the static cell
    /// it was written as, whose value is the content the cell holds
    /// when the program starts.
    StaticCell {
        type_: Term,
        call: Term,
    },
    /// A `type`. The first `parameters` binders of its type are its
    /// parameters, the same variables in the result of every
    /// constructor; the rest are its indices. `tag` is the width of the
    /// tag `#[tag(W)]` fixes (`language/syntax.md`, Attributes).
    Former {
        type_: Term,
        parameters: u32,
        tag: Option<TagWidth>,
    },
    /// The constructor `number` of `former`, counted from zero, and its
    /// name, where the source names it: a `type` that nothing binds is
    /// its shape (`language/syntax.md`, A `type` inside another value),
    /// which the names of its constructors are part of, so two that
    /// differ only by them are two blocks.
    Constructor {
        type_: Term,
        former: Member,
        number: ConstructorNumber,
        name: Option<luminus_structures::Name>,
    },
}

impl Declaration {
    /// How the member gives its value, the groups its readers split
    /// members by. O(1).
    #[must_use]
    pub fn giving(self) -> Giving {
        match self {
            Self::Definition { .. } | Self::Declared { .. } => Giving::Body,
            Self::External { .. } => Giving::External,
            Self::StaticCell { .. } => Giving::StaticCell,
            Self::Former { .. } | Self::Constructor { .. } => Giving::Data,
        }
    }

    /// The type of a definition whose body is not written yet. O(1).
    #[must_use]
    pub fn declared(self) -> Option<Term> {
        if let Self::Declared { type_ } = self {
            Some(type_)
        } else {
            None
        }
    }

    /// The evidence that it is a definition that failed. O(1).
    #[must_use]
    pub fn failed(self) -> Option<Failed> {
        match self {
            Self::External { failed, .. } => failed,
            Self::Declared { .. }
            | Self::Definition { .. }
            | Self::StaticCell { .. }
            | Self::Former { .. }
            | Self::Constructor { .. } => None,
        }
    }

    /// The type and the body of a definition. O(1).
    #[must_use]
    pub fn definition(self) -> Option<(Term, Term)> {
        if let Self::Definition { type_, body } = self {
            Some((type_, body))
        } else {
            None
        }
    }

    /// What an `external` states: its type, its mark, its binders before
    /// `...`, its polarities, its depth binder, and whether it is an
    /// operation on values. O(1).
    #[expect(
        clippy::type_complexity,
        reason = "the fields of the variant, each in its place"
    )]
    #[must_use]
    pub fn external(
        self,
    ) -> Option<(
        Term,
        Option<Class>,
        Option<u32>,
        Polarities,
        Option<u8>,
        bool,
    )> {
        if let Self::External {
            type_,
            mark,
            variadic,
            polarities,
            depth,
            on_values,
            failed: _,
        } = self
        {
            Some((type_, mark, variadic, polarities, depth, on_values))
        } else {
            None
        }
    }

    /// The type of a cell of static memory, and the call it was written as.
    /// O(1).
    #[must_use]
    pub fn static_cell(self) -> Option<(Term, Term)> {
        if let Self::StaticCell { type_, call } = self {
            Some((type_, call))
        } else {
            None
        }
    }

    /// The type of a `type`, how many of its binders are parameters, and
    /// its tag. O(1).
    #[must_use]
    pub fn former(self) -> Option<(Term, u32, Option<TagWidth>)> {
        if let Self::Former {
            type_,
            parameters,
            tag,
        } = self
        {
            Some((type_, parameters, tag))
        } else {
            None
        }
    }

    /// The type of a constructor, its former, its number and its name. O(1).
    #[must_use]
    pub fn constructor(
        self,
    ) -> Option<(
        Term,
        Member,
        ConstructorNumber,
        Option<luminus_structures::Name>,
    )> {
        if let Self::Constructor {
            type_,
            former,
            number,
            name,
        } = self
        {
            Some((type_, former, number, name))
        } else {
            None
        }
    }

    #[must_use]
    pub fn type_(self) -> Term {
        match self {
            Self::Declared { type_ }
            | Self::Definition { type_, .. }
            | Self::External { type_, .. }
            | Self::StaticCell { type_, .. }
            | Self::Former { type_, .. }
            | Self::Constructor { type_, .. } => type_,
        }
    }
}
