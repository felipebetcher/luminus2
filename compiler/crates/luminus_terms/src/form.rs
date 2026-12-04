//! The forms of a core term, as a reader sees them.

use luminus_structures::{Id, Name};

use crate::inferable::Inferable;
use crate::store::{Node, StatementKind};

/// A term of one store: a builder or the block frozen from it. It is a
/// structure and where its sites start among the sites of its store
/// (`store.rs`): a builder writes each site in its node, so the start is
/// zero there, and so it is for a structure that has no site. Two terms
/// of one store are equal exactly when they are one structure with the
/// same names and the same sites.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Term(pub(crate) Id<Node>, pub(crate) u32);

/// A branch of a case, or its motive: the names it binds and a body
/// under them. It is no term, and stands only in a case. It holds where
/// its sites start, as a term does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Branch(pub(crate) Id<Node>, pub(crate) u32);

/// Where the sites of the children of a node start: the start of the
/// node, and for each child, in the order `store.rs` gives the children
/// of its form, an offset from it or an absolute start. Empty for a node
/// with no site below it, whose children start at zero.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Offsets<'t> {
    pub(crate) base: u32,
    pub(crate) words: &'t [u32],
}

/// The bit of an offset that says it is an absolute start.
pub(crate) const ABSOLUTE: u32 = 1 << 31;

impl<'t> Offsets<'t> {
    pub(crate) const NONE: Self = Self {
        base: 0,
        words: &[],
    };

    /// Where the sites of the child of an ordinal start. O(1).
    pub(crate) fn of(self, ordinal: usize) -> u32 {
        match self.words.get(ordinal) {
            None => 0,
            Some(&word) if word & ABSOLUTE != 0 => word & !ABSOLUTE,
            Some(&word) => self.base + word,
        }
    }

    /// The offsets from an ordinal on, for a part of the children.
    pub(crate) fn from(self, ordinal: usize) -> Self {
        Self {
            base: self.base,
            words: self.words.get(ordinal..).unwrap_or(&[]),
        }
    }

    pub(crate) fn term(self, word: u32, ordinal: usize) -> Term {
        Term(
            Id::from_word(word).expect("a child is a term"),
            self.of(ordinal),
        )
    }

    /// The term of a word, none for the word of none.
    pub(crate) fn term_at(self, word: u32, ordinal: usize) -> Option<Term> {
        Id::from_word(word).map(|term| Term(term, self.of(ordinal)))
    }

    pub(crate) fn branch(self, word: u32, ordinal: usize) -> Option<Branch> {
        Id::from_word(word).map(|branch| Branch(branch, self.of(ordinal)))
    }
}

/// What a `Site` indexes.
#[derive(Debug)]
pub struct SiteMark;

/// The site of a mention or of a sort, a number of its block. Reading a
/// block at a site of another block makes the path of the two.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Site(pub(crate) Id<SiteMark>);

impl Site {
    /// Its place among the sites of its block, counted from zero.
    #[must_use]
    pub fn index(self) -> usize {
        self.0.index()
    }
}

/// A member of a block, by its position among the members.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Member(pub(crate) u32);

impl Member {
    #[must_use]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A slot of the table of imports of a block.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Import(pub(crate) u32);

impl Import {
    #[must_use]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// What a mention names: a member of its own block, which stands at the
/// block's levels, or a member of another block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target {
    Own(Member),
    Imported(Import),
}

/// An unknown of a builder. A frozen block holds none.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Unknown(pub(crate) u32);

impl Unknown {
    /// Its place among the unknowns of its builder, in the order made.
    #[must_use]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The unknown of a frozen block: there is none.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Never {}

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
    pub const BINDERS: u32 = 21;

    /// The polarity of the binder at `position`.
    #[must_use]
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
    pub fn with_unknown<V>(self, change: impl FnOnce(U) -> V) -> Kinded<V> {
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
    /// Whether the value given it at each call is one the program has in
    /// hand (`language/memory.md`, Arrays), so that it is in hand where
    /// it is in scope: a binder of the goal of a decided hole for a local
    /// of its site that was in hand there, "a local of a hole, as it was
    /// at the site". The checker alone writes one.
    pub in_hand: bool,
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
    pub fn renamed(&self, target: &mut impl FnMut(Target) -> Target) -> Self {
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
/// language it is, and whether it gives a proof; the `n` of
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
    pub acts: Acts,
    pub termination: Option<Termination>,
    pub known: Option<Known>,
    pub gives_proof: bool,
    pub budget: Option<std::num::NonZeroU64>,
    pub only_when_closed: bool,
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
    pub fn renamed(&self, target: &mut impl FnMut(Target) -> Target) -> Self {
        let Self {
            acts,
            termination,
            known,
            gives_proof,
            budget,
            only_when_closed,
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
    pub fn renamed(&self, target: &mut impl FnMut(Target) -> Target) -> Self {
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
    pub declared: u32,
    pub defined: u32,
}

/// A name the rules of the language know (`language/theory.md`,
/// Conversion and equality). A block states which of its members are
/// these, each with the members its rule produces, and the rules check
/// that the member has the shape the rule reads: so any type of that
/// shape may be stated, and a wrong statement is refused.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Known {
    /// The proposition of one constructor and no field.
    Unit,
    /// The proposition of no constructor.
    Empty,
    /// `Equal(T, left, right)`, whose one constructor is at
    /// `(T, left, left)`. Its rows give `unit` and `empty`.
    Equal { unit: Target, empty: Target },
    /// `Equivalent(T, Related, objective, a, b)`: the least equivalence
    /// that holds `Related`.
    Equivalent,
    /// `Quotient(T, Related, objective)`, whose one constructor holds a
    /// `T`. Two of its values are equal where `equivalent` says.
    Quotient { equivalent: Target },
    /// The former of a judgment read off a type (`luminus_rules`,
    /// `judgment.rs`): `Objective`, `Splits`, `Capturable` and `NoMask`
    /// declared formers of one type, `NoSize` and `Plain` definitions of
    /// one type that the judgment proves. A hole of it is decided by
    /// reading its type.
    Judged(Judgment),
    /// `Fractional(Token)` of `memory.lus`, the trait of what splits by
    /// part (`language/tokens.md`, The moves): a `type` of one parameter,
    /// a family of tokens over one binder of the known `Part`. Its instance
    /// at a declared former is the instance of `Splits` there
    /// (`Instance`).
    Fractional,
    /// `Divisible(Token)` of `memory.lus`, the trait of what is cut by
    /// field with no shell (`language/tokens.md`, Cutting and mending): a
    /// `type` of one parameter, a family of tokens over a cell's type, its
    /// address and a part. The cut through an instance gives the token
    /// at each field of the record in the program, at the same part, and
    /// the mend takes them all back (`luminus_rules`, `cells.rs`).
    Divisible,
    /// `Shelled(Token)` of `memory.lus`, the trait of what is cut by field
    /// with a shell (`language/tokens.md`, Cutting and mending): a `type`
    /// of one parameter, a family of tokens over a cell's type, its
    /// address, its content and a part. The cut through an instance is
    /// that of an access, its pieces and its shell of the family
    /// (`luminus_rules`, `cells.rs`).
    Shelled,
    /// The instance of a judgment at a former, the slot of the table of
    /// instances it is declared at (`language/tokens.md`, The table of
    /// instances): its type, past the binders of a function type, is the
    /// judgment at a type whose head is `former`. Proved by a definition
    /// or assumed by an `external`.
    Instance { judgment: Judgment, former: Target },
    /// `depth(P)`, a declared function of one type to the `Natural`: the
    /// largest bound of a mask the type reaches (`language/proofs.md`,
    /// Depth), which decided arithmetic reads by reading `P`.
    Depth { natural: Target },
    /// `nodes(T, value)`, a declared function to the `Natural`: the
    /// number of constructors a value is made of, which decided
    /// arithmetic reads on a value written with a constructor.
    Nodes { natural: Target },
    /// A declared former of the library that the backend's table lays
    /// out (`language/compilation.md`, Layout), or that the rules of a
    /// record in a cell read (`Memory`). The trust boundary its
    /// declaration already is.
    Former {
        table: Option<Table>,
        memory: Option<Memory>,
        /// Of the `Array`: the `List` and the `Content` its cells are,
        /// `List(Content(T))` of an `Array(T, n)` (`language/memory.md`,
        /// Arrays).
        cells: Option<[Target; 2]>,
    },
    /// An allocator of `memory.lus`, a declared function whose result is a
    /// tuple whose last field is of a `type` of two constructors, the
    /// first of no field and the second of one, as `Option`: in a run of
    /// the checker it never fails, and gives the second at a new address
    /// and new tokens of the checker's memory (`luminus_rules`,
    /// `equation.rs`, `allocated_call`).
    Allocates,
    /// The address in read-only static data of a value its keys give,
    /// which the linker resolves (`text_address` and `constant_address`
    /// of `memory.lus`): a declared function that runs, each of whose
    /// binders is a key or chosen at compile time. A call of it at value
    /// forms is a value form (`language/values.md`, Value forms;
    /// `luminus_rules`, `constant.rs`).
    StaticAddress,
    /// `at_offset(T, n, at, from, count)` of `memory.lus`: a declared
    /// function of five binders whose result is a `Pointer`, the range of
    /// `count` cells from the cell `from` of the array at `at`. A call
    /// whose arguments in the program are value forms is a value form, so
    /// the address of an element at a closed index inside a constant is
    /// one (`language/values.md`, Value forms; `luminus_rules`,
    /// `constant.rs`), and a call is a step of an address (`cells.rs`,
    /// `address_step`).
    AtOffset,
    /// `retype(T, U, at, fits)` of `memory.lus`: a declared function of
    /// four binders whose result is a `Pointer`, the address `at` seen at
    /// the type `U`. A value form as `AtOffset` is, and over a range of
    /// one cell, the step to that cell (`cells.rs`, `address_step`).
    Retype,
    /// `with_address(T, at, a, not_null, fits)` of `memory.lus`: a
    /// declared function of five binders whose result is a tuple whose
    /// first field is a `Pointer`, the address `at` moved to the number
    /// `a`. It moves an address within its allocation
    /// (`language/memory.md`, The number of an address), so the address it
    /// gives is of the allocation of `at` (`addresses.rs`, `allocation`).
    WithAddress,
    /// `outer(F, at, field, is)` of `memory.lus`, C's `container_of`: a
    /// declared function of four binders, a type, two addresses of it and
    /// a proof, to an address of it. A call whose `field` is in normal
    /// form the address of a field of the record at `r` is typed as the
    /// type of `r` and converts to `r`; any other `field` is refused
    /// (`luminus_rules`, `forms.rs`, `outer_result`).
    Outer,
    /// `pack(T, item)` (`packs`) or `unpack(T, item)` of `bytes.lus`: a
    /// declared function of a type and a value to the same value at
    /// alignment 1, `Unaligned(T)` of the former `unaligned`, or back.
    /// Each undoes the other by computation, and the frame of a cell of
    /// `Unaligned` of a record reads its fields through them
    /// (`luminus_rules`, `cells.rs`).
    Packing { packs: bool, unaligned: Target },
    /// `from_bits(precision, bits)` of `floats.lus`: a declared function of
    /// a precision and an unsigned word to the tuple of a float and a
    /// proof, whose bits `bits_of` (`NumberOf::Bits`) reads. A call of it
    /// at a closed word, projected to its float, is a float literal
    /// (`language/values.md`, Literals).
    FromBits { bits_of: Target },
    /// `lane(v, i)` of `simd.lus`, a declared function of a vector and a
    /// `Natural` to a `Natural`: the number lane `i` holds, which a vector
    /// is known by as an integer is by its number. A call of it reads
    /// the statements of what made the vector (`luminus_rules`,
    /// `equation.rs`).
    Lane,
    /// `splat` and `insert` of `simd.lus`, which a vector literal is
    /// written with: a declared function whose result is a tuple whose
    /// first field is a vector. Its call at value forms, projected to the
    /// vector, is a value form (`language/values.md`, Value forms;
    /// `luminus_rules`, `constant.rs`).
    VectorLiteral,
    /// `layout(T)`, a declared function of one type to `Layout`, a `type`
    /// of no binder whose twelve constructors are those of
    /// `language/memory.md`, Layout: the checker computes it
    /// (`luminus_rules`, `layout.rs`).
    Layout,
    /// `rep(T, value)`, a declared function of a type and a value of it,
    /// with `layout` beside it: the value seen through the layout of its
    /// type, which the checker computes by that layout
    /// (`luminus_rules`, `rep.rs`).
    Rep { layout: Target },
    /// What `rep` of the member `rep` gives at a kind of layout whose
    /// words are written by the library, each a definition: of the cells
    /// of an array, of an integer and of an address.
    RepWord { word: RepWord, rep: Target },
    /// `Computes(T, from, to)`, a definition whose body is `equal` at
    /// its three binders: a lemma whose type is a function to it states
    /// a rule of computation.
    Computes { equal: Target },
    /// `Gives(P)`, a definition of one type that is that type: a lemma
    /// whose type is a function to it states a rule of the goal `P`
    /// (`language/theory.md`, Rules of a goal).
    Gives,
    /// `Natural`: a `type` of two constructors, the first of no field
    /// and the second of one field of the type itself. A closed value of
    /// it is held in binary (`language/values.md`, Literals).
    Natural,
    /// `Integer`: a `type` of two constructors, each of one field of
    /// `natural`.
    Integer { natural: Target },
    /// `List(T)`: a `type` of one parameter and two constructors, the
    /// first of no field and the second of a `T` and a list.
    List,
    /// `Content(T)`: a `type` of one parameter and two constructors, the
    /// first of no field and the second of a `T`, what a cell holds.
    /// An `Array(T, n)` fits a `List` of it (`language/memory.md`,
    /// Arrays).
    Content,
    /// `Effects(done)`: the token of effects, a `type` of one parameter,
    /// the events done (`language/library.md`, `main`).
    Effects,
    /// `Event`: an event of the trace, a `type` of no parameter.
    Event,
    /// `Exited`: what a program that ends by `exit` gives, a `type` of no
    /// parameter.
    Exited,
    /// `Result(T, E)`: a `type` of two parameters.
    Result,
    /// `replicate(T, count, item)`, a definition of a type, a `Natural`
    /// and a `T` to a `List(T)`: the list of `count` copies of `item`,
    /// which an array that repeats an item a count that is no closed
    /// number is (`language/values.md`, Lists and arrays).
    Replicate,
    /// `whole(layout)`, a definition of a `Layout` to a `Bool`: whether
    /// the bytes of a value give all of it, which the rules compute where
    /// they trust the walk of `Plain` to prove its definition.
    Whole,
    /// `size_of(layout)`, a definition of a `Layout` to a `Natural`: the
    /// bytes of a layout, which the rules compute where they trust the
    /// walk of `NoSize` to prove its definition.
    SizeOf,
    /// `array_length(T, n, a)`, a declared function of three binders,
    /// the last an erased `Array(T, n)`, to an `Equal` at its second:
    /// the length of the cells of an array, which a list seen as an
    /// array proves (`Primitive::Sized`).
    ArrayLength,
    /// `Obligations(thread, owed)` of `threads.lus`, a declared former of
    /// two binders, the second a `List` of the companion, to a `tracked`
    /// sort: what a thread owes (`language/concurrency.md`, Waits). An
    /// `unbounded` loop carries one at `.Nil` of that `List`, which its
    /// entry and each call of its name take (`language/syntax.md`, May
    /// not end).
    Obligations { list: Target },
    /// `waited` of `threads.lus`, a declared `tracked` function whose
    /// result is the `Obligations` of the companion it is given: a wait,
    /// which spends an observation of a signal among those named
    /// (`language/concurrency.md`, A turn that waits). A call of a join
    /// point that gives one at its binder of that `Obligations`, made of
    /// that binder, is a turn that waits (`luminus_typing`, `join.rs`).
    Waited { obligations: Target },
    /// `progressed` of `effects.lus`, a declared `tracked` function whose
    /// first binder is a `List`, the trace at the head of a turn, and
    /// whose result is an `Effects`: what a turn of a server loop gives at
    /// the `Effects` the loop carries, with the proof that it made
    /// progress (`language/values.md`, How it ends, 4). A call of a join
    /// point that gives one at a binder of an `Effects` whose trace is the
    /// first argument is a turn of a server loop (`luminus_typing`,
    /// `join.rs`).
    Progressed,
    /// `static(T, value)` of `memory.lus`, a declared function of a type
    /// and a `constant` of it to a `constant Pointer` of it: a cell of
    /// static memory, which stands only as the whole value of a
    /// definition at the top level (`language/values.md`,
    /// `memory.static`).
    StaticCell,
    /// `Frame(T, at)`, a declared former of a type and an address to a
    /// `tracked` sort: the mark of a cell in the frame, which only the
    /// member stated `EndCell` takes.
    Frame,
    /// `end_cell`, a declared function to `Unit` with one binder of a
    /// `Frame`: the end of a cell in the frame, which takes its mark.
    EndCell,
    /// A declared function of a value the program has in hand to what such
    /// a value is: `held(T, value) -> Filled(value)` and
    /// `held_bounded(T, value) -> Bounded(value)`. A call stands only on a
    /// value in hand (`luminus_rules`, `call.rs`, `held_in_hand`).
    Held,
    /// `Sign`: a `type` of two constructors of no field, unsigned then
    /// signed.
    Sign,
    /// `Width`: a `type` of four constructors of no field, of 8, 16, 32
    /// and 64 bits.
    Width,
    /// `FixedInteger(sign, width)`, a declared former.
    FixedInteger { sign: Target, width: Target },
    /// `Part`: a `type` of no binder, a number of the table of
    /// operators whose names the module of its former gives
    /// (`language/values.md`, Operators).
    Part,
    /// `Rational`: a `type` of no binder, a number of the table of
    /// operators whose names the module of its former gives.
    Rational,
    /// `fraction(t, b)` of a fraction type `of`: a `type` of no binder
    /// whose value decided arithmetic reads as the rational `top(x) /
    /// bottom(x)`, `top` of the `Integer` where `signed` and of the
    /// `Natural` otherwise, `bottom` of the `Natural`, and this member the
    /// value of the ratio `t / b` (`luminus_rules`, `reading.rs`). The
    /// laws, the functions and the orders of the type name this member.
    Fraction {
        of: Target,
        top: Target,
        bottom: Target,
        signed: bool,
    },
    /// A law of the fraction type of the member `of` (`Known::Fraction`),
    /// which decided arithmetic reads where a hole states it read it.
    /// Checked by reading its type.
    FractionLaw { law: FractionLaw, of: Target },
    /// An operation of the number system `of`: the `Natural`, the
    /// `Integer`, or the member `fraction` of a fraction type. Conversion
    /// and decided arithmetic read it as that operation, whatever its
    /// body (`luminus_rules`, `reading.rs`), and the rules check the
    /// body computes it (`Operation`).
    Operation { operation: Operation, of: Target },
    /// The number of a literal in the number system `of`, the `Natural`
    /// or the `Integer`: a declared function computed in binary on a
    /// literal word or float (`luminus_rules`, `numbers.rs`).
    NumberOf { number: NumberOf, of: Target },
    /// `View(T, N)`, the trait of a view of a type into a number system
    /// (`language/proofs.md`, Decided arithmetic, Terms): a `type` of two
    /// parameters and one constructor, whose first field is the number
    /// of a value, `function (x: T) -> N`.
    View,
    /// The instance of `View` at the former `former`, from the table of
    /// instances: its type, past the binders of the former in order, is
    /// `View` at the former applied to them. The row of `Equal` at a
    /// declared former reads it (`luminus_rules`, `equality.rs`).
    ViewOf { view: Target, former: Target },
    /// `Opened(name, kind, thread, bound)` of `invariant.lus`, the token of
    /// an invariant that is open: a declared former to a `tracked` sort
    /// whose binder at 1 is of a `type` of three constructors, `.Atomic`
    /// of no field, `.Local` of one and `.Sequential` of one, a `List` of
    /// addresses. While one is held whose kind is not `.Local`, what runs
    /// is one instruction (`luminus_rules`, `replay/region.rs`).
    Opened,
    /// `Mask(thread, bound)` of `invariant.lus`, the right of a thread to
    /// open invariants below a bound: a declared former of two binders to
    /// a `tracked` sort. `first` is the first thread, a declared value of
    /// the type of its first binder, and `bound` the `type` of its second,
    /// whose first constructor, `.Top`, has no field
    /// (`luminus_values`, `enumerations.rs`, `BoundForm`). The body of
    /// `main` is entered under `Mask(first, .Top)` (`language/library.md`,
    /// `main`).
    Mask { first: Target, bound: Target },
    /// `Device(T, at, part)` of `device.lus`, the right to use the
    /// register at a declared address: a `type` of three parameters, a
    /// sort, a `Pointer` of it and a `Part`, to a `tracked` sort. The body
    /// of `main` is entered under the whole `Device` of each declared
    /// value of type `Pointer(T)` (`language/library.md`, `main`).
    Device,
    /// A declared function an atomic region reads by its role: an
    /// instruction of the target on memory, an observation or the
    /// resolution of a prophecy (`language/concurrency.md`, Invariants).
    Instruction(Instruction),
}

/// What a declared function a role names is to an atomic region
/// (`Known::Instruction`; `language/concurrency.md`, Invariants). An
/// operation on values plays no role: its declaration states it
/// (`Declaration::External`, `on_values`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Instruction {
    /// One atomic instruction on memory (`atomic.lus`).
    Atomic,
    /// One instruction on a sequential cell, at the address its binder at
    /// this position takes.
    Sequential { at: u8 },
    /// No instruction: `observe` of `threads.lus`, a declared `tracked`
    /// function, which stands in a region after its one instruction, once
    /// for it (`language/concurrency.md`, A turn that waits).
    Observation,
    /// No instruction: `resolve` of `prophecy.lus`, a declared function
    /// that runs and emits no code, which a region admits any number of
    /// times.
    Resolution,
}

/// The words `rep` gives by a definition of the library (`Known::RepWord`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RepWord {
    /// `rep_cells(T, cells)`: the cells of an array, each value seen
    /// through the layout of the element.
    Cells,
    /// `fixed_integer_bytes(sign, width, x)`: the bytes of an integer.
    Integer,
    /// `address_rep(T, at)`: an address, its number, the size of what it
    /// points to and its pieces.
    Address,
}

/// How the backend's table lays out a declared former
/// (`language/compilation.md`, Layout; `Known::Former`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Table {
    /// One byte: `Byte`, of no binder.
    Byte,
    /// One word, an address: `Pointer(T)` and `Thread(R)`, of one type.
    Address,
    /// `Array(T, n)`: `n` times `T`.
    Array,
    /// `Unaligned(T)`: `T` at alignment 1.
    Unaligned,
    /// `Float(precision)`: the unsigned integer of its width, of a
    /// precision of two constructors of no field, single then double.
    Float,
    /// `Vector(sign, width, lanes)`: `count(lanes)` integers of the sign
    /// and the width, the count the library's `count` gives of the lanes
    /// (`language/memory.md`, Vectors).
    Vector { count: Target },
}

impl Table {
    /// The same row with each member it names renamed.
    #[must_use]
    pub fn renamed(self, target: &mut impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::Vector { count } => Self::Vector {
                count: target(count),
            },
            Self::Byte | Self::Address | Self::Array | Self::Unaligned | Self::Float => self,
        }
    }
}

/// What a declared former of `memory.lus` is to the rules of a record in
/// a cell (`luminus_rules`, `cells.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Memory {
    /// `Pointer(T)`, an address.
    Pointer,
    /// `Access(T, at, content, part)`, the right to use a cell.
    Access,
    /// `Shell(T, at, content, part, taken, kept)`, what is left of an
    /// access to a record when its fields are taken.
    Shell,
}

impl Known {
    /// The same name with each member its rule produces renamed.
    #[must_use]
    pub fn renamed(self, target: &mut impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::Equal { unit, empty } => Self::Equal {
                unit: target(unit),
                empty: target(empty),
            },
            Self::Quotient { equivalent } => Self::Quotient {
                equivalent: target(equivalent),
            },
            Self::Computes { equal } => Self::Computes {
                equal: target(equal),
            },
            Self::Depth { natural } => Self::Depth {
                natural: target(natural),
            },
            Self::Nodes { natural } => Self::Nodes {
                natural: target(natural),
            },
            Self::Obligations { list } => Self::Obligations { list: target(list) },
            Self::Waited { obligations } => Self::Waited {
                obligations: target(obligations),
            },
            Self::Mask { first, bound } => Self::Mask {
                first: target(first),
                bound: target(bound),
            },
            Self::Integer { natural } => Self::Integer {
                natural: target(natural),
            },
            Self::FixedInteger { sign, width } => Self::FixedInteger {
                sign: target(sign),
                width: target(width),
            },
            Self::Operation { operation, of } => Self::Operation {
                operation: operation.renamed(&mut *target),
                of: target(of),
            },
            Self::NumberOf { number, of } => Self::NumberOf {
                number: number.renamed(&mut *target),
                of: target(of),
            },
            Self::FromBits { bits_of } => Self::FromBits {
                bits_of: target(bits_of),
            },
            Self::Packing { packs, unaligned } => Self::Packing {
                packs,
                unaligned: target(unaligned),
            },
            Self::Instance { judgment, former } => Self::Instance {
                judgment,
                former: target(former),
            },
            Self::ViewOf { view, former } => Self::ViewOf {
                view: target(view),
                former: target(former),
            },
            Self::Rep { layout } => Self::Rep {
                layout: target(layout),
            },
            Self::RepWord { word, rep } => Self::RepWord {
                word,
                rep: target(rep),
            },
            Self::Former {
                table,
                memory,
                cells,
            } => Self::Former {
                table: table.map(|table| table.renamed(target)),
                memory,
                cells: cells.map(|[list, content]| [target(list), target(content)]),
            },
            // A name that names no member gives its fields as they are.
            Self::Unit => Self::Unit,
            Self::Empty => Self::Empty,
            Self::Equivalent => Self::Equivalent,
            Self::Judged(inner) => Self::Judged(inner),
            Self::Fractional => Self::Fractional,
            Self::Divisible => Self::Divisible,
            Self::Shelled => Self::Shelled,
            Self::Gives => Self::Gives,
            Self::Layout => Self::Layout,
            Self::Lane => Self::Lane,
            Self::VectorLiteral => Self::VectorLiteral,
            Self::Allocates => Self::Allocates,
            Self::StaticAddress => Self::StaticAddress,
            Self::AtOffset => Self::AtOffset,
            Self::Retype => Self::Retype,
            Self::WithAddress => Self::WithAddress,
            Self::Outer => Self::Outer,
            Self::Natural => Self::Natural,
            Self::List => Self::List,
            Self::Content => Self::Content,
            Self::Effects => Self::Effects,
            Self::Progressed => Self::Progressed,
            Self::Event => Self::Event,
            Self::Exited => Self::Exited,
            Self::Result => Self::Result,
            Self::ArrayLength => Self::ArrayLength,
            Self::Replicate => Self::Replicate,
            Self::Whole => Self::Whole,
            Self::SizeOf => Self::SizeOf,
            Self::StaticCell => Self::StaticCell,
            Self::Frame => Self::Frame,
            Self::EndCell => Self::EndCell,
            Self::Held => Self::Held,
            Self::Sign => Self::Sign,
            Self::Width => Self::Width,
            Self::Part => Self::Part,
            Self::Rational => Self::Rational,
            Self::Opened => Self::Opened,
            Self::Device => Self::Device,
            Self::View => Self::View,
            Self::Instruction(inner) => Self::Instruction(inner),
            Self::Fraction {
                of,
                top,
                bottom,
                signed,
            } => Self::Fraction {
                of: target(of),
                top: target(top),
                bottom: target(bottom),
                signed,
            },
            Self::FractionLaw { law, of } => Self::FractionLaw {
                law,
                of: target(of),
            },
        }
    }
}

/// A judgment the checker reads off a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Judgment {
    /// `Objective(P)`: a `P` does not depend on what a thread has seen.
    Objective,
    /// `Splits(T)`: every token a `T` holds has a part.
    Splits,
    /// `Capturable(P)`: a `P` is objective held at `ghost`.
    Capturable,
    /// `NoSize(T)`: the layout of `T` has no byte.
    NoSize,
    /// `Plain(T)`: every list of `size(T)` numbers is a value of `T`.
    Plain,
    /// `NoMask(S)`: `S` mentions no former of its thread.
    NoMask,
    /// `OneValue(T)`: every value of `T` is one value.
    OneValue,
    /// The bounds of a mask a type reaches (`language/proofs.md`, Depth),
    /// which `depth` is the largest of: asked by `reach`, never a goal.
    Depth,
}

impl Judgment {
    /// The judgment a known name is the former of.
    #[must_use]
    pub fn of(known: Known) -> Option<Self> {
        match known {
            Known::Judged(Self::Depth) => None,
            Known::Judged(judgment) => Some(judgment),
            Known::Unit
            | Known::Empty
            | Known::Equal { .. }
            | Known::Equivalent
            | Known::Quotient { .. }
            | Known::Fractional
            | Known::Divisible
            | Known::Shelled
            | Known::Instance { .. }
            | Known::Depth { .. }
            | Known::Nodes { .. }
            | Known::Former { .. }
            | Known::Allocates
            | Known::StaticAddress
            | Known::AtOffset
            | Known::Retype
            | Known::WithAddress
            | Known::Outer
            | Known::Packing { .. }
            | Known::FromBits { .. }
            | Known::Lane
            | Known::VectorLiteral
            | Known::Layout
            | Known::Rep { .. }
            | Known::RepWord { .. }
            | Known::Computes { .. }
            | Known::Gives
            | Known::Natural
            | Known::Integer { .. }
            | Known::List
            | Known::Content
            | Known::Effects
            | Known::Event
            | Known::Exited
            | Known::Result
            | Known::Replicate
            | Known::Whole
            | Known::SizeOf
            | Known::ArrayLength
            | Known::Obligations { .. }
            | Known::Waited { .. }
            | Known::Progressed
            | Known::StaticCell
            | Known::Frame
            | Known::EndCell
            | Known::Held
            | Known::Sign
            | Known::Width
            | Known::FixedInteger { .. }
            | Known::Part
            | Known::Rational
            | Known::Fraction { .. }
            | Known::FractionLaw { .. }
            | Known::Operation { .. }
            | Known::NumberOf { .. }
            | Known::View
            | Known::ViewOf { .. }
            | Known::Opened
            | Known::Mask { .. }
            | Known::Device
            | Known::Instruction(_) => None,
        }
    }

    /// The judgment whose instance at a former an instance of the trait a
    /// known name is: the judgment of its former, and `Splits` of
    /// `Fractional` (`language/proofs.md`, `Splits`).
    #[must_use]
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other role is the judgment `of` gives, which names each"
    )]
    pub fn instanced_by(known: Known) -> Option<Self> {
        match known {
            Known::Fractional => Some(Self::Splits),
            known => Self::of(known),
        }
    }

    /// Whether a fact of the judgment `fact` answers for this one: its
    /// own, and `Objective` for `Capturable`.
    #[must_use]
    pub fn answered_by(self, fact: Self) -> bool {
        self == fact || (self == Self::Capturable && fact == Self::Objective)
    }

    /// What decides the judgment at a declared former of a class
    /// (`language/theory.md`, What a type is made of). A former of class
    /// `free` or `linear` gives data, which holds no token and no fact of
    /// a thread: `Objective`, `Splits`, `Capturable` and `NoMask` read its
    /// arguments, and its layout is its instance's to state. A proposition
    /// holds no token and no fact of a thread, and has no byte; a `ghost`
    /// former holds no token, so it splits and is of no thread; a
    /// `tracked` one held at `ghost`, what a lambda captures, is no
    /// resource. Neither of those has a byte, and no byte is a value of
    /// them, so none is plain. Every other answer is the former's
    /// instance, and `Capturable` reads that of `Objective`. A class not
    /// stated is asked of the instance.
    #[must_use]
    pub fn at_declared(self, class: Option<Class>) -> AtDeclared {
        match (self, class) {
            (Self::Depth, _) => AtDeclared::Holds,
            (Self::Plain, Some(Class::Proposition | Class::Ghost | Class::Tracked)) => {
                AtDeclared::Fails
            }
            (_, Some(Class::Proposition))
            | (Self::Splits | Self::NoMask | Self::NoSize, Some(Class::Ghost))
            | (Self::Capturable | Self::NoSize, Some(Class::Tracked)) => AtDeclared::Holds,
            (
                Self::Objective | Self::Splits | Self::Capturable | Self::NoMask,
                Some(Class::Free | Class::Linear),
            ) => AtDeclared::Arguments,
            (Self::Capturable, _) => AtDeclared::Instance(Self::Objective),
            (judgment, _) => AtDeclared::Instance(judgment),
        }
    }
}

/// What decides a judgment at a declared former (`Judgment::at_declared`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AtDeclared {
    /// The class answers: it holds.
    Holds,
    /// The class answers: it fails.
    Fails,
    /// It holds as the arguments the walk enters do.
    Arguments,
    /// It holds where the former has an instance of this judgment and its
    /// premises hold.
    Instance(Judgment),
}

/// What a block states it read of a member that plays a role, beside
/// its terms (`Block::rules`), as the rules that read it ask for it: the
/// kind of the role, which with the member it names where it names one
/// (`Known::stating`) is the one key the rules look a mention up by. A
/// rule of computation names its own lemma; `layout` names none, since a
/// run has one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stating {
    /// The lemma of a rule of computation, which names itself.
    Rule,
    /// The instance of a judgment at the former it names, from the table
    /// of instances (`Known::Instance`).
    Instance(Judgment),
    /// The instance of `View` at the former it names (`Known::ViewOf`).
    View,
    /// What reads the number of an unsigned integer of the former it
    /// names (`NumberOf::Natural`).
    NaturalOf,
    /// What reads the number of a signed integer of the former it names
    /// (`NumberOf::Integer`).
    IntegerOf,
    /// `from_bits` of the `bits_of` it names.
    FromBits,
    /// A word of the `rep` it names.
    RepWord(RepWord),
    /// The member `fraction` of the fraction type it names.
    Fraction,
    /// A law of the fraction member it names.
    Law(LawKind),
    /// `pack` (`packs`) or `unpack` of the `Unaligned` former it names.
    Packing {
        packs: bool,
    },
    /// `layout`, which names no member: what lays a type out, asked of
    /// each binder that runs and at each copy (`copies.rs`).
    Layout,
    /// `replicate`, which names no member: the list an array that
    /// repeats an item is (`Known::Replicate`).
    Replicate,
    /// `whole` and `size_of`, which name no member: what the definition
    /// of a judgment of memory computes (`Known::Whole`, `SizeOf`).
    Whole,
    SizeOf,
}

/// What kind of law of a fraction type a law is: `KeepsRatio` says
/// besides whether it asks the top above zero.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LawKind {
    BottomPositive,
    TopPositive,
    KeepsRatio,
    OneSpelling,
}

impl FractionLaw {
    /// The kind of the law.
    #[must_use]
    pub fn kind(self) -> LawKind {
        match self {
            Self::BottomPositive => LawKind::BottomPositive,
            Self::TopPositive => LawKind::TopPositive,
            Self::KeepsRatio { .. } => LawKind::KeepsRatio,
            Self::OneSpelling => LawKind::OneSpelling,
        }
    }
}

/// How a rule asks for a member stated a known name (`Known::asked_by`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AskedBy {
    /// By the name alone: `Content`, `List` and the types of `main`.
    Alone,
    /// By what a block states it read of it, and the member the name
    /// names, where it names one.
    Stating(Stating, Option<Target>),
}

impl Known {
    /// How a rule asks for a member stated this name: by the name alone,
    /// or by what a block states it read of it and the member the name
    /// names; none for a name no rule asks for. O(1).
    #[must_use]
    pub fn asked_by(self) -> Option<AskedBy> {
        Some(match self {
            Self::NumberOf {
                number: NumberOf::Natural { fixed },
                ..
            } => AskedBy::Stating(Stating::NaturalOf, Some(fixed)),
            Self::NumberOf {
                number: NumberOf::Integer { fixed },
                ..
            } => AskedBy::Stating(Stating::IntegerOf, Some(fixed)),
            Self::FromBits { bits_of } => AskedBy::Stating(Stating::FromBits, Some(bits_of)),
            Self::RepWord { word, rep } => AskedBy::Stating(Stating::RepWord(word), Some(rep)),
            Self::Fraction { of, .. } => AskedBy::Stating(Stating::Fraction, Some(of)),
            Self::FractionLaw { law, of } => AskedBy::Stating(Stating::Law(law.kind()), Some(of)),
            Self::Packing { packs, unaligned } => {
                AskedBy::Stating(Stating::Packing { packs }, Some(unaligned))
            }
            Self::Layout => AskedBy::Stating(Stating::Layout, None),
            Self::Replicate => AskedBy::Stating(Stating::Replicate, None),
            Self::Whole => AskedBy::Stating(Stating::Whole, None),
            Self::SizeOf => AskedBy::Stating(Stating::SizeOf, None),
            Self::Instance { judgment, former } => {
                AskedBy::Stating(Stating::Instance(judgment), Some(former))
            }
            Self::ViewOf { former, .. } => AskedBy::Stating(Stating::View, Some(former)),
            Self::Content
            | Self::List
            | Self::Effects
            | Self::Event
            | Self::Exited
            | Self::Result => AskedBy::Alone,
            Self::Unit
            | Self::Empty
            | Self::Equal { .. }
            | Self::Equivalent
            | Self::Quotient { .. }
            | Self::Judged(_)
            | Self::Fractional
            | Self::Divisible
            | Self::Shelled
            | Self::Depth { .. }
            | Self::Nodes { .. }
            | Self::Former { .. }
            | Self::Allocates
            | Self::StaticAddress
            | Self::AtOffset
            | Self::Retype
            | Self::WithAddress
            | Self::Outer
            | Self::Lane
            | Self::VectorLiteral
            | Self::Rep { .. }
            | Self::Computes { .. }
            | Self::Gives
            | Self::Natural
            | Self::Integer { .. }
            | Self::ArrayLength
            | Self::Obligations { .. }
            | Self::Waited { .. }
            | Self::Progressed
            | Self::StaticCell
            | Self::Frame
            | Self::EndCell
            | Self::Held
            | Self::Sign
            | Self::Width
            | Self::FixedInteger { .. }
            | Self::Part
            | Self::Rational
            | Self::Operation { .. }
            | Self::NumberOf { .. }
            | Self::View
            | Self::Opened
            | Self::Mask { .. }
            | Self::Device
            | Self::Instruction(_) => return None,
        })
    }

    /// What a block states it read of a member stated this name, and the
    /// member the name names, where a rule asks for it by that member;
    /// none for a name no rule asks for so (`asked_by`). O(1).
    #[must_use]
    pub fn stating(self) -> Option<(Stating, Option<Target>)> {
        match self.asked_by()? {
            AskedBy::Stating(stating, member) => Some((stating, member)),
            AskedBy::Alone => None,
        }
    }
}

/// A law of a fraction type, as its type states it of `top`, `bottom`
/// and `fraction`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FractionLaw {
    /// `0 < bottom(x)`.
    BottomPositive,
    /// `0 < top(x)`: every value is above zero.
    TopPositive,
    /// `top(fraction(t, b)) * b == t * bottom(fraction(t, b))` where `0 <
    /// b`, and where `above` where `0 < t` too.
    KeepsRatio { above: bool },
    /// `a == b` where `top(a) * bottom(b) == top(b) * bottom(a)`: each
    /// ratio has one spelling.
    OneSpelling,
}

/// An operation only the checker writes (`Form::Primitive`): one kind
/// of node over a fixed set of operations, as GHC holds its primitive
/// operations and LLVM its intrinsics. Each states its type beside it,
/// and its rule derives the type and compares. Each holds its parts by
/// name, a part the rules infer as an `Inferable`: `I` is a list of
/// parts the rules infer and `C` one of parts that only check, slices
/// where a builder is given them (`WrittenPrimitive`), `Inferables` and
/// `Terms` where a form is read (`Form::Primitive`). A walk that reads
/// every part alike takes them in the order a node holds them (`parts`).
#[derive(Clone, Copy, Debug)]
pub enum Primitive<I, C> {
    /// The address of the field of that number, counted from zero among
    /// the fields of the constructor of that number, in the cell at
    /// `address`; its type is `Pointer` of the cell of the field
    /// (`language/memory.md`, A record in a cell, A variant in a cell). A
    /// record is the case of its one constructor.
    FieldAddress {
        constructor: ConstructorNumber,
        field: u32,
        address: Inferable,
    },
    /// The cut of an access to a record by field, a tuple of its type:
    /// into the access to the cell of each field in the program, the
    /// `tracked` fields of its content and the shell (`language/memory.md`,
    /// A record in a cell).
    Cut { access: Inferable },
    /// The cut of a token of a record through an instance of `Divisible`,
    /// into the token at each field in the program (`language/tokens.md`,
    /// Cutting and mending); through one of `Shelled`, the cut of a token
    /// of the instance's family as of an access, its pieces and its shell
    /// of that family.
    CutThrough {
        instance: Inferable,
        token: Inferable,
    },
    /// The mend of a token of a record by field, of its type, from the
    /// shell of a cut and a piece for each field the cut gives, in order.
    Mend { shell: Inferable, pieces: I },
    /// The mend of a token of a record through an instance of
    /// `Divisible`, from the token at each field in the program, in order.
    MendThrough { instance: Inferable, pieces: I },
    /// The values of an array where code runs, of its type, `Array(T, n)`
    /// written out: its value is the list of `.Initialized` of each item,
    /// a list of the type of its cells, `List(Content(T))` written out
    /// (`language/memory.md`, Arrays).
    Array { cells_type: Term, items: C },
    /// The values of an array where code runs that repeats one item, taken
    /// `n` times, `n` a closed number, as `Array`.
    RepeatedArray { cells_type: Term, item: Term },
    /// A list of cells where an array is expected, seen at its type,
    /// `Array(T, n)` written out: the cells, a `List(Content(T))`, the
    /// proof of their length, and the mention of `array_length` that
    /// states it at `T` and `n` (`language/memory.md`, The length of a
    /// content). Its value is that of the cells.
    Sized {
        cells: Inferable,
        proof: Term,
        statement: Inferable,
    },
    /// The address of a cell of a some-type `S` viewed at values of the
    /// binders it leaves out, each erased (`language/memory.md`, Views):
    /// its type is `Pointer` of the value's type at them. An address
    /// grants nothing: only a move of a view makes a token at it.
    View { address: Inferable, values: I },
    /// A move of a view: a token of a cell of a some-type taken at its
    /// view, `into` it, or back. Its type is the access it gives
    /// (`language/memory.md`, Views).
    Viewed { into: bool, token: Inferable },
    /// The value in a cell, read for its tag by a `match` on its address
    /// (`language/syntax.md`, A `match` on an address): a token at the
    /// cell, an access or a shell whose content is `.Initialized(value)`,
    /// which it looks at and does not take, and the value, erased, which
    /// is its value. Its type is the cell's.
    Tag { token: Inferable, value: Inferable },
}

/// A primitive as whoever writes one gives it to the builder
/// (`TermBuilder::primitive`), its lists slices.
pub type WrittenPrimitive<'a> = Primitive<&'a [Inferable], &'a [Term]>;

impl<I, C> Primitive<I, C>
where
    I: IntoIterator,
    I::Item: std::borrow::Borrow<Inferable>,
    C: IntoIterator,
    C::Item: std::borrow::Borrow<Term>,
{
    /// The same primitive with its lists in vectors of its own, apart
    /// from the store it was read from. O(the parts).
    pub fn owned(self) -> Primitive<Vec<Inferable>, Vec<Term>> {
        use std::borrow::Borrow;
        let inferred = |list: I| list.into_iter().map(|each| *each.borrow()).collect();
        match self {
            Self::FieldAddress {
                constructor,
                field,
                address,
            } => Primitive::FieldAddress {
                constructor,
                field,
                address,
            },
            Self::Cut { access } => Primitive::Cut { access },
            Self::CutThrough { instance, token } => Primitive::CutThrough { instance, token },
            Self::Mend { shell, pieces } => Primitive::Mend {
                shell,
                pieces: inferred(pieces),
            },
            Self::MendThrough { instance, pieces } => Primitive::MendThrough {
                instance,
                pieces: inferred(pieces),
            },
            Self::Array { cells_type, items } => Primitive::Array {
                cells_type,
                items: items.into_iter().map(|each| *each.borrow()).collect(),
            },
            Self::RepeatedArray { cells_type, item } => {
                Primitive::RepeatedArray { cells_type, item }
            }
            Self::Sized {
                cells,
                proof,
                statement,
            } => Primitive::Sized {
                cells,
                proof,
                statement,
            },
            Self::View { address, values } => Primitive::View {
                address,
                values: inferred(values),
            },
            Self::Viewed { into, token } => Primitive::Viewed { into, token },
            Self::Tag { token, value } => Primitive::Tag { token, value },
        }
    }

    /// Each part, in the order a node holds them (`store.rs`): the order
    /// of the fields of its variant, a list in its order. O(the parts).
    pub fn parts(self, mut part: impl FnMut(Term)) {
        use std::borrow::Borrow;
        match self {
            Self::FieldAddress { address: one, .. }
            | Self::Cut { access: one }
            | Self::Viewed { token: one, .. } => part(one.term()),
            Self::CutThrough {
                instance: first,
                token: second,
            }
            | Self::Tag {
                token: first,
                value: second,
            } => {
                part(first.term());
                part(second.term());
            }
            Self::Mend {
                shell: first,
                pieces: list,
            }
            | Self::MendThrough {
                instance: first,
                pieces: list,
            }
            | Self::View {
                address: first,
                values: list,
            } => {
                part(first.term());
                for each in list {
                    part(each.borrow().term());
                }
            }
            Self::Array { cells_type, items } => {
                part(cells_type);
                for item in items {
                    part(*item.borrow());
                }
            }
            Self::RepeatedArray { cells_type, item } => {
                part(cells_type);
                part(item);
            }
            Self::Sized {
                cells,
                proof,
                statement,
            } => {
                part(cells.term());
                part(proof);
                part(statement.term());
            }
        }
    }
}

/// An operation of a number system (`Known::Operation`), whatever the
/// system. A variant names a member beside the system where a rule
/// writes it: the sum the equations of a product are written with, the
/// `Unit` and the `Empty` an order of the `Natural` computes to, the
/// `Integer` a signed difference gives.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Operation {
    /// `a + b`.
    Sum,
    /// `a - b`: of the `Natural`, zero where `b` is above `a`, but where
    /// a third binder holds the proof that `b <= a`; of a fraction type
    /// with no sign, given that `b` is below `a`.
    Difference,
    /// `a - b` of two `Natural`, an `integer`.
    SignedDifference { integer: Target },
    /// `-x`.
    Negation,
    /// `a · b`, with the `sum` of the system.
    Product { sum: Target },
    /// `x / 2`: of the `Natural`, rounded down.
    Half,
    /// `a / b`: of the `Natural`, rounded down, and 0 by zero; of the
    /// `Integer`, rounded towards zero, and 0 by zero; of a fraction
    /// type, exact, and of one with a sign owing `b` not zero, a third
    /// binder.
    Quotient,
    /// What `a / b` leaves: of the `Natural`, `a` by zero; of the
    /// `Integer`, of the sign of `a`.
    Remainder,
    /// `x / m` of the `Integer` by a `Natural`, rounded down.
    FlooredQuotient,
    /// What `x / m` rounded down leaves, a `Natural`.
    Modulo,
    /// The lesser of two values.
    Minimum,
    /// The greater of two values.
    Maximum,
    /// `1 / x` of a fraction type.
    Inverse,
    /// Two to the power `w`, by `sum`.
    PowerOfTwo { sum: Target },
    /// The quotients counted by a division that takes one unit of its
    /// dividend a step (`library/prelude.lus`, `quotient_count`).
    QuotientCount,
    /// What is left of the countdown of that division.
    RemainderCount,
    /// `a <= b`, a proposition: of the `Natural`, `unit` or `empty`.
    LessOrEqual { unit: Target, empty: Target },
    /// `a < b`, a proposition.
    Less,
}

impl Operation {
    /// The same operation with each member it names renamed.
    #[must_use]
    pub fn renamed(self, mut target: impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::SignedDifference { integer } => Self::SignedDifference {
                integer: target(integer),
            },
            Self::Product { sum } => Self::Product { sum: target(sum) },
            Self::PowerOfTwo { sum } => Self::PowerOfTwo { sum: target(sum) },
            Self::LessOrEqual { unit, empty } => Self::LessOrEqual {
                unit: target(unit),
                empty: target(empty),
            },
            Self::Sum
            | Self::Difference
            | Self::Negation
            | Self::Half
            | Self::Quotient
            | Self::Remainder
            | Self::FlooredQuotient
            | Self::Modulo
            | Self::Minimum
            | Self::Maximum
            | Self::Inverse
            | Self::QuotientCount
            | Self::RemainderCount
            | Self::Less => self,
        }
    }
}

/// The number of a literal (`Known::NumberOf`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NumberOf {
    /// The number of an unsigned integer of the fixed former `fixed`.
    Natural { fixed: Target },
    /// The number of an integer of a fixed sign and width.
    Integer { fixed: Target },
    /// The number the bits of a float spell, `bits_of` of `floats.lus`, a
    /// declared function of a precision and a float: the bits of a float
    /// literal (`luminus_rules`, `floats.rs`).
    Bits,
}

impl NumberOf {
    /// The same number with each member it names renamed.
    #[must_use]
    pub fn renamed(self, mut target: impl FnMut(Target) -> Target) -> Self {
        match self {
            Self::Natural { fixed } => Self::Natural {
                fixed: target(fixed),
            },
            Self::Integer { fixed } => Self::Integer {
                fixed: target(fixed),
            },
            Self::Bits => self,
        }
    }
}

/// What a member of a block is. Each term is closed.
/// The width of a tag `#[tag(W)]` fixes: one of the four unsigned
/// integers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TagWidth {
    U8,
    U16,
    U32,
    U64,
}

impl TagWidth {
    /// Its bytes.
    #[must_use]
    pub const fn bytes(self) -> u8 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

/// The place of a constructor among those of its `type`, counted from
/// zero in the order the `type` declares them. It has no public field
/// and no literal pattern, so no rule names a constructor by a bare
/// number: one is read from what a declaration, a `match` or a value
/// says, made by the table of the library's types read by their place
/// (`luminus_values`, `enumerations.rs`), or is the one constructor of a
/// type of one (`ONLY`). Its number is read and made only where a term,
/// a value and that table are defined (`luminus_cli`, `structure.rs`,
/// `RAW_CONSTRUCTOR_NUMBERS`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConstructorNumber(pub(crate) u32);

impl ConstructorNumber {
    /// The one constructor of a type that has one: a record, a tuple
    /// type, an instance, a class of a quotient.
    pub const ONLY: Self = Self(0);

    /// The constructor of a number, counted from zero. Only the places
    /// `RAW_CONSTRUCTOR_NUMBERS` lists call it.
    #[must_use]
    #[inline]
    pub const fn of_raw(number: u32) -> Self {
        Self(number)
    }

    /// The number of the constructor, counted from zero. Only the places
    /// `RAW_CONSTRUCTOR_NUMBERS` lists call it.
    #[must_use]
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// The constructor a closed `Natural` names, its words least first:
    /// the `kept` of a shell is `.Some(n)` where a write started the
    /// constructor `n`, from 0 (`language/memory.md`, The shell). None
    /// past what a word holds.
    #[must_use]
    pub fn of_natural(words: &[u32]) -> Option<Self> {
        match words {
            [] => Some(Self(0)),
            &[word] => Some(Self(word)),
            _ => None,
        }
    }

    /// The closed `Natural` that names the constructor in the `kept` of
    /// a shell, its words least first (`of_natural`).
    #[must_use]
    pub fn natural(self) -> Vec<u32> {
        match self.0 {
            0 => Vec::new(),
            word => vec![word],
        }
    }

    /// Each constructor of a type of `count` of them, in order.
    pub fn each(count: usize) -> impl DoubleEndedIterator<Item = Self> + ExactSizeIterator {
        let count = u32::try_from(count).expect("a type has fewer constructors than a word holds");
        (0..count).map(Self)
    }

    /// The item of this constructor in a list of one for each
    /// constructor of its type, in order; none past the last.
    #[must_use]
    #[inline]
    pub fn item<T>(self, items: &[T]) -> Option<&T> {
        items.get(self.0 as usize)
    }
}

/// A constructor printed where it has no name: its number.
impl std::fmt::Display for ConstructorNumber {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(formatter)
    }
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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
        match self {
            Self::Declared { type_ } => Some(type_),
            Self::Definition { .. }
            | Self::External { .. }
            | Self::StaticCell { .. }
            | Self::Former { .. }
            | Self::Constructor { .. } => None,
        }
    }

    /// The type and the body of a definition. O(1).
    #[must_use]
    pub fn definition(self) -> Option<(Term, Term)> {
        match self {
            Self::Definition { type_, body } => Some((type_, body)),
            Self::Declared { .. }
            | Self::External { .. }
            | Self::StaticCell { .. }
            | Self::Former { .. }
            | Self::Constructor { .. } => None,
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
        match self {
            Self::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
                on_values,
            } => Some((type_, mark, variadic, polarities, depth, on_values)),
            Self::Declared { .. }
            | Self::Definition { .. }
            | Self::StaticCell { .. }
            | Self::Former { .. }
            | Self::Constructor { .. } => None,
        }
    }

    /// The type of a cell of static memory, and the call it was written as.
    /// O(1).
    #[must_use]
    pub fn static_cell(self) -> Option<(Term, Term)> {
        match self {
            Self::StaticCell { type_, call } => Some((type_, call)),
            Self::Declared { .. }
            | Self::Definition { .. }
            | Self::External { .. }
            | Self::Former { .. }
            | Self::Constructor { .. } => None,
        }
    }

    /// The type of a `type`, how many of its binders are parameters, and
    /// its tag. O(1).
    #[must_use]
    pub fn former(self) -> Option<(Term, u32, Option<TagWidth>)> {
        match self {
            Self::Former {
                type_,
                parameters,
                tag,
            } => Some((type_, parameters, tag)),
            Self::Declared { .. }
            | Self::Definition { .. }
            | Self::External { .. }
            | Self::StaticCell { .. }
            | Self::Constructor { .. } => None,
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
        match self {
            Self::Constructor {
                type_,
                former,
                number,
                name,
            } => Some((type_, former, number, name)),
            Self::Declared { .. }
            | Self::Definition { .. }
            | Self::External { .. }
            | Self::StaticCell { .. }
            | Self::Former { .. } => None,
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

/// A term, one level deep. `U` is what an unknown is to the reader.
#[derive(Clone, Copy, Debug)]
pub enum Form<'t, U> {
    /// A variable: the binder it names (`Index`, `scope.rs`).
    Variable(crate::Index),
    Mention(Target, Option<Site>),
    /// A sort of a class, at the level its site names; with none, at the
    /// lowest level, below every level (`lowest`).
    Sort(Option<Class>, Option<Site>),
    FunctionType {
        kind: Kinded<U>,
        binders: Binders<'t>,
        /// Under every binder.
        result: Term,
    },
    Function {
        kind: Kinded<U>,
        binders: Binders<'t>,
        /// Under every binder.
        body: Term,
    },
    /// A call that gives every argument.
    Application {
        function: Inferable,
        arguments: Terms<'t>,
    },
    /// Statements that each bind names for those after them, then a
    /// result under all of them. A case among the statements has a rest
    /// (`SequenceStatement::Case`).
    Sequence {
        statements: Statements<'t>,
        result: Term,
    },
    /// A case with no rest, whose value is the case's: a `match`. It
    /// binds no name.
    Match(Case<'t>),
    /// A tuple type: its binders are its fields.
    TupleType {
        binders: Binders<'t>,
    },
    /// A value of a tuple type, one term for each field.
    Tuple {
        fields: Terms<'t>,
    },
    /// The field `field`, counted from zero among the fields, of a value
    /// of a tuple type or of a `type` of one constructor.
    Projection {
        value: Inferable,
        field: u32,
    },
    /// An operation only the checker writes, with the type it states and
    /// its parts by name (`Primitive`). Its rule derives the type and
    /// compares it with the one stated.
    Primitive {
        type_: Term,
        primitive: Primitive<Inferables<'t>, Terms<'t>>,
    },
    /// A value of the type `from` seen at the type `to`, along a proof
    /// that the two types are equal (`language/theory.md`, Cast). Only
    /// the checker writes one.
    Cast {
        from: Term,
        to: Term,
        proof: Inferable,
        value: Term,
    },
    /// A hole the checker decided (`language/proofs.md`, Proofs), by the
    /// certificate (`arithmetic.rs`, in words). Only the checker writes
    /// one. It is closed: `goal` is a function type that reads nothing of
    /// the scope, whose first `locals` binders are the locals the proof
    /// reads and whose other binders are its hypotheses, each at the type
    /// the reading read it at; its result is what is proved. So a term
    /// that substitutes into the scope never reaches what the certificate
    /// was made for: the proof is applied to the values of the locals and
    /// the hypotheses at its site.
    Decided {
        goal: Term,
        locals: u32,
        certificate: &'t [u32],
    },
    /// The proof that `family` gives equal types at two equal values:
    /// `proof` is of the equality of `left` and `right`
    /// (`language/theory.md`, Ap). Only the checker writes one.
    Ap {
        family: Inferable,
        left: Term,
        right: Term,
        proof: Inferable,
    },
    /// A number, in binary: a `Natural`, or an integer of a fixed sign
    /// and width, as its type says (`language/values.md`, Literals).
    /// The magnitude is words of 32 bits, the lowest first, with no
    /// zero word at its high end (`luminus_structures::natural`).
    Number {
        type_: Term,
        negative: bool,
        magnitude: &'t [u32],
    },
    /// A closed number, above zero, more than a value of the `Natural`
    /// the term states: `.Successor` that many times over it, in one
    /// node.
    Offset {
        type_: Term,
        by: &'t [u32],
        rest: Term,
    },
    /// The values of a list, in order, at the type the term states.
    List {
        type_: Term,
        items: Terms<'t>,
    },
    /// An unknown, read in the scope it was made in: `under` binders were
    /// opened since, and stand between that scope and this mention.
    Unknown {
        unknown: U,
        under: u32,
    },
}

impl<'t, U> Form<'t, U> {
    /// The variable a term is, by its index. O(1).
    #[must_use]
    pub fn variable(self) -> Option<crate::Index> {
        match self {
            Self::Variable(index) => Some(index),
            Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The member a term mentions, and the site it is read at. O(1).
    #[must_use]
    pub fn mention(self) -> Option<(Target, Option<Site>)> {
        match self {
            Self::Mention(target, site) => Some((target, site)),
            Self::Variable(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The class of a sort, and the site of its level. O(1).
    #[must_use]
    pub fn sort(self) -> Option<(Option<Class>, Option<Site>)> {
        match self {
            Self::Sort(class, site) => Some((class, site)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The kind, the binders and the result of a function type. O(1).
    #[must_use]
    pub fn function_type(self) -> Option<(Kinded<U>, Binders<'t>, Term)> {
        match self {
            Self::FunctionType {
                kind,
                binders,
                result,
            } => Some((kind, binders, result)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The kind, the binders and the body of a function. O(1).
    #[must_use]
    pub fn function(self) -> Option<(Kinded<U>, Binders<'t>, Term)> {
        match self {
            Self::Function {
                kind,
                binders,
                body,
            } => Some((kind, binders, body)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The function and the arguments of an application. O(1).
    #[must_use]
    pub fn application(self) -> Option<(Inferable, Terms<'t>)> {
        match self {
            Self::Application {
                function,
                arguments,
            } => Some((function, arguments)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The case at a cursor, as `StatementCursor::word` gives it: the
    /// statement of a sequence there, with its rest, or a `match`, which
    /// stands at the cursor of zero. None where no case stands there.
    /// O(1).
    #[must_use]
    pub fn case_at(self, cursor: u32) -> Option<CaseAt<'t>> {
        match self {
            Self::Sequence { statements, .. } => match statements.read(statements.at(cursor))? {
                (SequenceStatement::Case(take), _) => Some(CaseAt::Statement(take)),
                (
                    SequenceStatement::Bind { .. }
                    | SequenceStatement::Open { .. }
                    | SequenceStatement::Join { .. },
                    _,
                ) => None,
            },
            Self::Match(case) => (cursor == 0).then_some(CaseAt::Match(case)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The case of a `match`. O(1).
    #[must_use]
    pub fn case(self) -> Option<Case<'t>> {
        match self {
            Self::Match(case) => Some(case),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The statements and the result of a sequence. O(1).
    #[must_use]
    pub fn sequence(self) -> Option<(Statements<'t>, Term)> {
        match self {
            Self::Sequence { statements, result } => Some((statements, result)),
            Self::Match(..)
            | Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The binders of a tuple type. O(1).
    #[must_use]
    pub fn tuple_type(self) -> Option<Binders<'t>> {
        match self {
            Self::TupleType { binders } => Some(binders),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The fields of a tuple. O(1).
    #[must_use]
    pub fn tuple(self) -> Option<Terms<'t>> {
        match self {
            Self::Tuple { fields } => Some(fields),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The value a field is read of, and the field. O(1).
    #[must_use]
    pub fn projection(self) -> Option<(Inferable, u32)> {
        match self {
            Self::Projection { value, field } => Some((value, field)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The type and the primitive of a call of a primitive. O(1).
    #[must_use]
    pub fn primitive(self) -> Option<(Term, Primitive<Inferables<'t>, Terms<'t>>)> {
        match self {
            Self::Primitive { type_, primitive } => Some((type_, primitive)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The two types, the proof and the value of a cast. O(1).
    #[must_use]
    pub fn cast(self) -> Option<(Term, Term, Inferable, Term)> {
        match self {
            Self::Cast {
                from,
                to,
                proof,
                value,
            } => Some((from, to, proof, value)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The goal, the locals and the certificate of a decided hole. O(1).
    #[must_use]
    pub fn decided(self) -> Option<(Term, u32, &'t [u32])> {
        match self {
            Self::Decided {
                goal,
                locals,
                certificate,
            } => Some((goal, locals, certificate)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The family, the two sides and the proof of an `ap`. O(1).
    #[must_use]
    pub fn ap(self) -> Option<(Inferable, Term, Term, Inferable)> {
        match self {
            Self::Ap {
                family,
                left,
                right,
                proof,
            } => Some((family, left, right, proof)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The type, the sign and the magnitude of a number. O(1).
    #[must_use]
    pub fn number(self) -> Option<(Term, bool, &'t [u32])> {
        match self {
            Self::Number {
                type_,
                negative,
                magnitude,
            } => Some((type_, negative, magnitude)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Offset { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The type of a number above another, by how much, and the rest. O(1).
    #[must_use]
    pub fn offset(self) -> Option<(Term, &'t [u32], Term)> {
        match self {
            Self::Offset { type_, by, rest } => Some((type_, by, rest)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::List { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// The type and the items of a list. O(1).
    #[must_use]
    pub fn list(self) -> Option<(Term, Terms<'t>)> {
        match self {
            Self::List { type_, items } => Some((type_, items)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::Unknown { .. } => None,
        }
    }

    /// An unknown, and how many binders were opened since its scope. O(1).
    #[must_use]
    pub fn unknown(self) -> Option<(U, u32)> {
        match self {
            Self::Unknown { unknown, under } => Some((unknown, under)),
            Self::Variable(..)
            | Self::Mention(..)
            | Self::Sort(..)
            | Self::FunctionType { .. }
            | Self::Function { .. }
            | Self::Application { .. }
            | Self::Sequence { .. }
            | Self::Match(..)
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::Projection { .. }
            | Self::Primitive { .. }
            | Self::Cast { .. }
            | Self::Decided { .. }
            | Self::Ap { .. }
            | Self::Number { .. }
            | Self::Offset { .. }
            | Self::List { .. } => None,
        }
    }

    /// Each part of a term of this form, one level deep, with how many
    /// binders of the term stand around it; `branch_form` opens a branch.
    /// A variable, a mention, a sort and an unknown have none. This is
    /// the one table of the parts of a form: whoever walks terms as
    /// written goes through it, on a stack of its own.
    pub fn parts<'b>(
        self,
        branch_form: impl Fn(Branch) -> BranchForm<'b>,
        part: &mut dyn FnMut(Term, u32),
    ) {
        match self {
            Self::Variable(_) | Self::Mention(..) | Self::Sort(..) | Self::Unknown { .. } => {}
            Self::FunctionType {
                binders,
                result: inside,
                ..
            }
            | Self::Function {
                binders,
                body: inside,
                ..
            } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    part(binder.type_, position as u32);
                    if let Default::Given(default) = binder.default {
                        part(default, position as u32);
                    }
                }
                part(inside, binders.len() as u32);
            }
            Self::TupleType { binders } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    part(binder.type_, position as u32);
                    if let Default::Given(default) = binder.default {
                        part(default, position as u32);
                    }
                }
            }
            Self::Application {
                function,
                arguments,
            } => {
                part(function.term(), 0);
                for argument in arguments.iter() {
                    part(argument, 0);
                }
            }
            Self::Sequence { statements, result } => {
                let mut before = 0;
                for statement in statements.iter() {
                    statement.parts(&branch_form, &mut |term, under| part(term, before + under));
                    before += statement.slots();
                }
                part(result, before);
            }
            Self::Match(case) => CaseAt::Match(case).parts(&branch_form, part),
            Self::Tuple { fields } => {
                for field in fields.iter() {
                    part(field, 0);
                }
            }
            Self::Projection { value, .. } => part(value.term(), 0),
            Self::Primitive { type_, primitive } => {
                part(type_, 0);
                primitive.parts(|term| part(term, 0));
            }
            Self::Number { type_, .. } => part(type_, 0),
            Self::Offset { type_, rest, .. } => {
                part(type_, 0);
                part(rest, 0);
            }
            Self::List { type_, items } => {
                part(type_, 0);
                for item in items.iter() {
                    part(item, 0);
                }
            }
            Self::Cast {
                from,
                to,
                proof,
                value,
            } => {
                for term in [from, to, proof.term(), value] {
                    part(term, 0);
                }
            }
            Self::Ap {
                family,
                left,
                right,
                proof,
            } => {
                for term in [family.term(), left, right, proof.term()] {
                    part(term, 0);
                }
            }
            Self::Decided { goal, .. } => part(goal, 0),
        }
    }

    /// The same form for a reader to whom an unknown is a `V`.
    pub fn with_unknown<V>(self, change: impl FnOnce(U) -> V) -> Form<'t, V> {
        match self {
            Self::Variable(index) => Form::Variable(index),
            Self::Mention(target, site) => Form::Mention(target, site),
            Self::Sort(class, site) => Form::Sort(class, site),
            Self::FunctionType {
                kind,
                binders,
                result,
            } => Form::FunctionType {
                kind: kind.with_unknown(change),
                binders,
                result,
            },
            Self::Function {
                kind,
                binders,
                body,
            } => Form::Function {
                kind: kind.with_unknown(change),
                binders,
                body,
            },
            Self::Application {
                function,
                arguments,
            } => Form::Application {
                function,
                arguments,
            },
            Self::Sequence { statements, result } => Form::Sequence { statements, result },
            Self::Match(case) => Form::Match(case),
            Self::TupleType { binders } => Form::TupleType { binders },
            Self::Tuple { fields } => Form::Tuple { fields },
            Self::Projection { value, field } => Form::Projection { value, field },
            Self::Primitive { type_, primitive } => Form::Primitive { type_, primitive },
            Self::Number {
                type_,
                negative,
                magnitude,
            } => Form::Number {
                type_,
                negative,
                magnitude,
            },
            Self::List { type_, items } => Form::List { type_, items },
            Self::Offset { type_, by, rest } => Form::Offset { type_, by, rest },
            Self::Cast {
                from,
                to,
                proof,
                value,
            } => Form::Cast {
                from,
                to,
                proof,
                value,
            },
            Self::Ap {
                family,
                left,
                right,
                proof,
            } => Form::Ap {
                family,
                left,
                right,
                proof,
            },
            Self::Decided {
                goal,
                locals,
                certificate,
            } => Form::Decided {
                goal,
                locals,
                certificate,
            },
            Self::Unknown { unknown, under } => Form::Unknown {
                unknown: change(unknown),
                under,
            },
        }
    }
}

/// A branch, one level deep.
#[derive(Clone, Copy, Debug)]
pub struct BranchForm<'t> {
    /// The fields of the constructor, then the hypotheses.
    pub names: BranchNames<'t>,
    /// The type of each hypothesis, the last names of the branch, under
    /// the names before it.
    pub hypotheses: Terms<'t>,
    /// Under every name.
    pub body: Term,
}

impl<'t> BranchForm<'t> {
    /// How many fields the branch binds: its names that are no
    /// hypotheses.
    #[must_use]
    pub fn fields(self) -> usize {
        self.names.len() - self.hypotheses.len()
    }

    /// The terms the branch holds, each with how many of its names it
    /// stands under: the type of each hypothesis, then the body.
    pub fn parts(self) -> impl Iterator<Item = (Term, u32)> + use<'t> {
        let fields = self.fields() as u32;
        self.hypotheses
            .iter()
            .enumerate()
            .map(move |(position, type_)| (type_, fields + position as u32))
            .chain(std::iter::once((self.body, self.names.len() as u32)))
    }
}

/// The arguments of an application.
#[derive(Clone, Copy, Debug)]
pub struct Terms<'t> {
    pub(crate) words: &'t [u32],
    /// One offset for each term.
    pub(crate) offsets: Offsets<'t>,
}

impl<'t> Terms<'t> {
    #[must_use]
    pub fn len(self) -> usize {
        self.words.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.words.is_empty()
    }

    #[must_use]
    pub fn get(self, index: usize) -> Term {
        self.offsets.term(self.words[index], index)
    }

    pub fn iter(self) -> impl Iterator<Item = Term> + use<'t> {
        (0..self.len()).map(move |index| self.get(index))
    }

    /// The terms from an index on.
    #[must_use]
    pub fn from(self, index: usize) -> Self {
        Self {
            words: &self.words[index..],
            offsets: self.offsets.from(index),
        }
    }
}

impl<'t> IntoIterator for Terms<'t> {
    type Item = Term;
    type IntoIter = EachTerm<'t>;

    fn into_iter(self) -> EachTerm<'t> {
        EachTerm {
            terms: self,
            next: 0,
        }
    }
}

/// Each term of a list of them, in order.
#[derive(Clone, Debug)]
pub struct EachTerm<'t> {
    terms: Terms<'t>,
    next: usize,
}

impl Iterator for EachTerm<'_> {
    type Item = Term;

    fn next(&mut self) -> Option<Term> {
        let term = (self.next < self.terms.len()).then(|| self.terms.get(self.next))?;
        self.next += 1;
        Some(term)
    }
}

/// Terms the rules infer, read from a place that holds them: the lists
/// of a primitive (`Primitive`).
#[derive(Clone, Copy, Debug)]
pub struct Inferables<'t>(pub(crate) Terms<'t>);

impl<'t> Inferables<'t> {
    #[must_use]
    pub fn len(self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(self) -> impl Iterator<Item = Inferable> + use<'t> {
        self.0.iter().map(Inferable::known)
    }
}

impl<'t> IntoIterator for Inferables<'t> {
    type Item = Inferable;
    type IntoIter = std::iter::Map<EachTerm<'t>, fn(Term) -> Inferable>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter().map(Inferable::known)
    }
}

/// A statement of a sequence. Its terms stand under the names of the
/// statements before it.
#[derive(Clone, Copy, Debug)]
pub enum SequenceStatement<'t> {
    /// Binds one name to a value of a type.
    Bind {
        type_: Term,
        name: Option<Name>,
        mark: Option<Class>,
        /// Whether its type is written `constant T`: its value is one
        /// the checker computes, and it has no cell where code runs.
        constant: bool,
        value: Term,
    },
    /// Binds one name for each field of a value of a tuple type or of a
    /// `type` of one constructor, in the order of the fields.
    Open {
        value: Inferable,
        names: BranchNames<'t>,
    },
    /// Takes a value of a `type` apart by its constructor, the branch of
    /// one constructor being the rest of the sequence (`Take`).
    Case(Take<'t>),
    /// Binds one name to a join point: a function of the code around
    /// it, typed in its scope, whose name is never a value
    /// (`language/values.md`, `loop`). The function stands under one
    /// more name than the statement, its own, so that it may call
    /// itself; its type stands under the names before the statement.
    Join {
        type_: Term,
        name: Option<Name>,
        value: Term,
        ends: Ends<'t>,
    },
}

/// A case where a term holds it, at a cursor of a sequence
/// (`Form::case_at`): a statement, whose rest is the rest of the
/// sequence, or a `match`. Its readers read both alike.
#[derive(Clone, Copy, Debug)]
pub enum CaseAt<'t> {
    Statement(Take<'t>),
    Match(Case<'t>),
}

impl<'t> CaseAt<'t> {
    /// The value the case takes apart.
    #[must_use]
    pub fn scrutinee(self) -> Inferable {
        match self {
            Self::Statement(take) => take.scrutinee,
            Self::Match(case) => case.scrutinee,
        }
    }

    #[must_use]
    pub fn motive(self) -> Branch {
        match self {
            Self::Statement(take) => take.motive,
            Self::Match(case) => case.motive,
        }
    }

    /// The rest of a statement; none for a `match`.
    #[must_use]
    pub fn rest(self) -> Option<Rest<'t>> {
        match self {
            Self::Statement(take) => Some(take.rest),
            Self::Match(_) => None,
        }
    }

    /// Each constructor with a branch of its own, and its branch, in the
    /// order of the numbers: the rest's is none of them.
    pub fn own(self) -> impl Iterator<Item = (ConstructorNumber, Branch)> + use<'t> {
        let (branches, class) = match self {
            Self::Statement(take) => (Some(take.branches), None),
            Self::Match(case) => case.arms.split(),
        };
        branches
            .into_iter()
            .flat_map(Branches::iter)
            .chain(class.map(|class| (ConstructorNumber::ONLY, class)))
    }

    /// The branch of every constructor with none of its own and that is
    /// not the rest's.
    #[must_use]
    pub fn default(self) -> Option<Branch> {
        match self {
            Self::Statement(take) => take.default,
            Self::Match(case) => case.arms.default(),
        }
    }

    /// The proof a case on a class of a quotient holds.
    #[must_use]
    pub fn respects(self) -> Option<Branch> {
        match self {
            Self::Statement(_) => None,
            Self::Match(case) => case.arms.respects(),
        }
    }

    /// What takes the constructor of a number: its own branch, the
    /// default, the rest of the sequence, or nothing, where the rule
    /// found that no value of it reaches the case. O(log branches).
    #[must_use]
    pub fn taker(self, number: ConstructorNumber) -> Taker<'t> {
        match self {
            Self::Statement(take) if take.rest.constructor == number => Taker::Rest(take.rest),
            Self::Statement(take) => Taker::of(take.branches.get(number), take.default),
            Self::Match(case) => case.arms.taker(number),
        }
    }

    /// The motive, each branch of a constructor, the default branch, then
    /// the proof of a quotient: every branch the case holds, each under
    /// the names before it.
    pub fn branches_held(self) -> impl Iterator<Item = Branch> + use<'t> {
        std::iter::once(self.motive())
            .chain(self.own().map(|(_, branch)| branch))
            .chain(self.default())
            .chain(self.respects())
    }

    /// Each part of the case but the types of the hypotheses of its rest,
    /// each with how many names it stands under past those around it: the
    /// value it takes apart first, then the parts of each branch it holds.
    pub fn parts<'b>(
        self,
        branch_form: &impl Fn(Branch) -> BranchForm<'b>,
        part: &mut dyn FnMut(Term, u32),
    ) {
        part(self.scrutinee().term(), 0);
        for branch in self.branches_held() {
            for (term, under) in branch_form(branch).parts() {
                part(term, under);
            }
        }
    }
}

/// What takes a constructor in a case (`CaseAt::taker`).
#[derive(Clone, Copy, Debug)]
pub enum Taker<'t> {
    /// Its own branch, which binds its fields.
    Own(Branch),
    /// The default branch, which binds no field.
    Default(Branch),
    /// The rest of the sequence, whose names the statement binds.
    Rest(Rest<'t>),
    /// Nothing: the rule of the case found that no value of the
    /// constructor reaches it.
    Unreached,
}

impl Taker<'_> {
    fn of(own: Option<Branch>, default: Option<Branch>) -> Self {
        match (own, default) {
            (Some(branch), _) => Self::Own(branch),
            (None, Some(branch)) => Self::Default(branch),
            (None, None) => Self::Unreached,
        }
    }
}

/// How a join point ends: the positions of its binders that every call
/// of it inside its body goes down by, in lexicographic order, or not at
/// all (`unbounded`); or it is a label, whose body is the rest of its
/// sequence after the names of its parameters, and its value the entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ends<'t> {
    Order(&'t [u32]),
    Unbounded,
    Rest(BranchNames<'t>),
}

/// A `match`, the one eliminator of a value of a `type` by its
/// constructor that is a form of its own: the value it takes apart, its
/// motive, the type of the case under one name, the value taken apart,
/// and what takes each constructor (`Arms`). Each branch binds the fields
/// of its constructor, then its hypotheses. A binding by a pattern with
/// the branches after its `else` is the same eliminator as a statement of
/// a sequence (`Take`).
#[derive(Clone, Copy, Debug)]
pub struct Case<'t> {
    pub scrutinee: Inferable,
    pub motive: Branch,
    pub arms: Arms<'t>,
}

/// What takes each constructor of the value a `match` takes apart.
/// Which constructors are left to a default branch, and which need no
/// branch since no value of them reaches the case, the type does not
/// say: a `type` declares its constructors, and the rule of the case
/// reads the declaration (`luminus_typing`, `matching.rs`).
#[derive(Clone, Copy, Debug)]
pub enum Arms<'t> {
    /// The branch of each constructor that has one of its own, by its
    /// number, and one for every other, which binds no field.
    Constructors {
        branches: Branches<'t>,
        default: Option<Branch>,
    },
    /// A case on a class of a quotient whose type is no proposition: the
    /// branch of its one constructor, and the proof that the branch gives
    /// one value for related values, under three names, two values and
    /// the proof that they are related.
    Quotient { class: Branch, respects: Branch },
}

impl<'t> Arms<'t> {
    /// The branches by constructor, or the class of a quotient.
    fn split(self) -> (Option<Branches<'t>>, Option<Branch>) {
        match self {
            Self::Constructors { branches, .. } => (Some(branches), None),
            Self::Quotient { class, .. } => (None, Some(class)),
        }
    }

    #[must_use]
    pub fn default(self) -> Option<Branch> {
        match self {
            Self::Constructors { default, .. } => default,
            Self::Quotient { .. } => None,
        }
    }

    #[must_use]
    pub fn respects(self) -> Option<Branch> {
        match self {
            Self::Constructors { .. } => None,
            Self::Quotient { respects, .. } => Some(respects),
        }
    }

    /// What takes the constructor of a number. O(log branches).
    #[must_use]
    pub fn taker(self, number: ConstructorNumber) -> Taker<'t> {
        match self {
            Self::Constructors { branches, default } => Taker::of(branches.get(number), default),
            Self::Quotient { class, .. } if number == ConstructorNumber::ONLY => Taker::Own(class),
            Self::Quotient { .. } => Taker::Unreached,
        }
    }
}

/// A statement that takes a value of a `type` apart by its constructor:
/// the value, the motive, the branch of each constructor that has one
/// and the default branch, as a `match` holds them, and the rest, the
/// branch of one more constructor that is the rest of the sequence
/// (`Rest`). Its names are names of the sequence, bound by the
/// statement, and what the case learns holds to the end of the sequence.
/// The type of the sequence where the case stands is the motive at the
/// value taken apart, and what follows it has the motive at the rest's
/// constructor over those names, as the branch of a `match` has. A case
/// on a class of a quotient that owes its proof is never one.
#[derive(Clone, Copy, Debug)]
pub struct Take<'t> {
    pub scrutinee: Inferable,
    pub motive: Branch,
    /// The branch of each constructor that has one, by its number: the
    /// rest's is none of them.
    pub branches: Branches<'t>,
    /// The branch of every constructor with no branch of its own and
    /// that is not the rest's. It binds no field.
    pub default: Option<Branch>,
    pub rest: Rest<'t>,
}

/// The constructor whose branch is the rest of a case's sequence, and
/// the names that branch binds there.
#[derive(Clone, Copy, Debug)]
pub struct Rest<'t> {
    pub constructor: ConstructorNumber,
    /// The fields of the constructor, then the hypotheses.
    pub names: BranchNames<'t>,
    /// The type of each hypothesis, the last of the names, under the
    /// names before it.
    pub hypotheses: Terms<'t>,
}

/// The record of the arms of a case that starts at `at` among `words`,
/// each word with the offset of its place: the default branch or zero,
/// the count of the pairs, then the number of a constructor and its
/// branch for each, in the order of the numbers, the rest's pair holding
/// zero for its branch. The answer is the default, the pairs and where
/// the record ends; none where the words hold none. O(1).
fn read_arms<'t>(
    words: &'t [u32],
    at: usize,
    offsets: Offsets<'t>,
) -> Option<(Option<Branch>, &'t [u32], usize)> {
    let &[default, count] = words.get(at..at + 2)? else {
        return None;
    };
    let end = at + 2 + 2 * count as usize;
    Some((offsets.branch(default, at), words.get(at + 2..end)?, end))
}

impl<'t> Case<'t> {
    /// The `match` whose record starts at `at` among `words`, each word
    /// with the offset of its place: the value taken apart, the motive,
    /// the proof of a quotient or zero, then the record of its arms
    /// (`read_arms`). With a proof, the arms are the one pair of the one
    /// constructor and no default. The one function that makes a `Case`
    /// of the record of a `match` (`store.rs`); none where the words hold
    /// none. Four others walk the same words by their offsets and make no
    /// `Case`, so a change of the layout changes them too: `arms_record`
    /// (`builder.rs`) writes them, `copy_arms` and `arms_words`
    /// (`block.rs`) and `arms_children` and `record_length` (`share.rs`)
    /// read them. O(1).
    pub(crate) fn read(words: &'t [u32], at: usize, offsets: Offsets<'t>) -> Option<Self> {
        let &[scrutinee, motive, respects] = words.get(at..at + 3)? else {
            return None;
        };
        let (default, pairs, _) = read_arms(words, at + 3, offsets)?;
        let arms = match offsets.branch(respects, at + 2) {
            None => Arms::Constructors {
                branches: Branches {
                    words: pairs,
                    offsets: offsets.from(at + 5),
                    rest: None,
                },
                default,
            },
            Some(respects) => {
                let (None, &[0, class]) = (default, pairs) else {
                    return None;
                };
                Arms::Quotient {
                    class: offsets.branch(class, at + 6)?,
                    respects,
                }
            }
        };
        Some(Case {
            scrutinee: Inferable::known(offsets.term_at(scrutinee, at)?),
            motive: offsets.branch(motive, at + 1)?,
            arms,
        })
    }
}

/// An arm of a case: its motive, the branch a constructor takes, the
/// default branch, or the proof a case on a quotient holds that its
/// branch gives one value for related values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arm {
    Motive,
    Constructor(ConstructorNumber),
    Default,
    Respects,
}

impl<'t> SequenceStatement<'t> {
    /// A statement that binds a name: its type, its name, its mark, whether
    /// it is a constant, and its value. O(1).
    #[expect(
        clippy::type_complexity,
        reason = "the fields of the variant, each in its place"
    )]
    #[must_use]
    pub fn bind(self) -> Option<(Term, Option<Name>, Option<Class>, bool, Term)> {
        match self {
            Self::Bind {
                type_,
                name,
                mark,
                constant,
                value,
            } => Some((type_, name, mark, constant, value)),
            Self::Open { .. } | Self::Case(..) | Self::Join { .. } => None,
        }
    }

    /// A statement that opens a value into names: the value and the names.
    /// O(1).
    #[must_use]
    pub fn open(self) -> Option<(Inferable, BranchNames<'t>)> {
        match self {
            Self::Open { value, names } => Some((value, names)),
            Self::Bind { .. } | Self::Case(..) | Self::Join { .. } => None,
        }
    }

    /// A case that takes a value apart, with its rest. O(1).
    #[must_use]
    pub fn case(self) -> Option<Take<'t>> {
        match self {
            Self::Case(take) => Some(take),
            Self::Bind { .. } | Self::Open { .. } | Self::Join { .. } => None,
        }
    }

    /// A join point: its type, its name, its value and where its paths end.
    /// O(1).
    #[must_use]
    pub fn join(self) -> Option<(Term, Option<Name>, Term, Ends<'t>)> {
        match self {
            Self::Join {
                type_,
                name,
                value,
                ends,
            } => Some((type_, name, value, ends)),
            Self::Bind { .. } | Self::Open { .. } | Self::Case(..) => None,
        }
    }

    /// Each part of the statement, with how many names of the sequence
    /// it stands under past those before the statement: the parts of
    /// `Form::parts`. The value a case takes apart is its first.
    pub fn parts<'b>(
        self,
        branch_form: &impl Fn(Branch) -> BranchForm<'b>,
        part: &mut dyn FnMut(Term, u32),
    ) {
        match self {
            Self::Bind { type_, value, .. } => {
                part(type_, 0);
                part(value, 0);
            }
            Self::Open { value, .. } => part(value.term(), 0),
            Self::Join { type_, value, .. } => {
                part(type_, 0);
                part(value, 1);
            }
            Self::Case(take) => {
                part(take.scrutinee.term(), 0);
                for (type_, under) in self.stated() {
                    part(type_, under);
                }
                for branch in CaseAt::Statement(take).branches_held() {
                    for (term, under) in branch_form(branch).parts() {
                        part(term, under);
                    }
                }
            }
        }
    }

    /// The type of each hypothesis of the rest of a case, with how many
    /// of the names of the statement it stands under.
    pub fn stated(self) -> impl Iterator<Item = (Term, u32)> + use<'t> {
        let (names, hypotheses) = match self {
            Self::Case(take) => (take.rest.names.len(), take.rest.hypotheses),
            Self::Bind { .. } | Self::Open { .. } | Self::Join { .. } => (
                0,
                Terms {
                    words: &[],
                    offsets: Offsets::NONE,
                },
            ),
        };
        let fields = (names - hypotheses.len()) as u32;
        hypotheses
            .iter()
            .enumerate()
            .map(move |(position, type_)| (type_, fields + position as u32))
    }

    /// How many names the statement binds.
    #[must_use]
    pub fn slots(&self) -> u32 {
        match self {
            Self::Bind { .. } => 1,
            Self::Join { ends, .. } => match ends {
                Ends::Rest(parameters) => 1 + parameters.len() as u32,
                Ends::Order(_) | Ends::Unbounded => 1,
            },
            Self::Open { names, .. } => names.len() as u32,
            Self::Case(take) => take.rest.names.len() as u32,
        }
    }
}

/// Where a statement of a sequence starts among the statements.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatementCursor(pub(crate) u32);

impl StatementCursor {
    /// Where a `match` stands, as its one case (`Form::case_at`).
    pub const MATCH: Self = Self(0);

    /// Where a reader of a `match` stands once it read its case.
    pub const PAST_MATCH: Self = Self(1);

    /// The cursor as a number, for whoever keeps where a sequence
    /// stopped.
    #[must_use]
    pub fn word(self) -> u32 {
        self.0
    }
}

/// The statements of a sequence. They are read in order, each in O(1).
#[derive(Clone, Copy, Debug)]
pub struct Statements<'t> {
    pub(crate) words: &'t [u32],
    pub(crate) count: u32,
    pub(crate) slots: u32,
    /// One offset for each word of the statements, read where the word
    /// is a term or a branch.
    pub(crate) offsets: Offsets<'t>,
}

impl<'t> Statements<'t> {
    /// How many statements there are.
    #[must_use]
    pub fn len(self) -> usize {
        self.count as usize
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.count == 0
    }

    /// How many names the statements bind together.
    #[must_use]
    pub fn slots(self) -> u32 {
        self.slots
    }

    /// Where the first statement starts.
    #[must_use]
    pub fn start(self) -> StatementCursor {
        StatementCursor(0)
    }

    /// The statement at a cursor and where the next one starts; none past
    /// the last, and none where the words there hold no statement, which
    /// a block read from bytes is refused for (`store.rs`,
    /// `sequence_stands`). The one decoder of the record of a statement.
    #[must_use]
    pub fn read(self, cursor: StatementCursor) -> Option<(SequenceStatement<'t>, StatementCursor)> {
        let at = cursor.0 as usize;
        let head = *self.words.get(at)?;
        let term = |at: usize| self.offsets.term_at(*self.words.get(at)?, at);
        let count = crate::store::head_count(head) as usize;
        let (statement, next) = match crate::store::statement_kind(head) {
            StatementKind::Bind => {
                let &[_, _, name, mark, _] = self.words.get(at..at + 5)? else {
                    return None;
                };
                let (mark, constant) = crate::store::unpack_mark(mark);
                let statement = SequenceStatement::Bind {
                    type_: term(at + 1)?,
                    name: Id::from_word(name),
                    mark,
                    constant,
                    value: term(at + 4)?,
                };
                (statement, at + 5)
            }
            StatementKind::Open => {
                let statement = SequenceStatement::Open {
                    value: Inferable::known(term(at + 1)?),
                    names: BranchNames {
                        words: self.words.get(at + 2..at + 2 + count)?,
                    },
                };
                (statement, at + 2 + count)
            }
            StatementKind::Join => {
                let &[_, _, name, ends, _] = self.words.get(at..at + 5)? else {
                    return None;
                };
                let words = self.words.get(at + 5..at + 5 + count)?;
                let statement = SequenceStatement::Join {
                    type_: term(at + 1)?,
                    name: Id::from_word(name),
                    value: term(at + 4)?,
                    ends: match ends {
                        crate::store::UNBOUNDED => Ends::Unbounded,
                        crate::store::LABEL => Ends::Rest(BranchNames { words }),
                        _ => Ends::Order(words),
                    },
                };
                (statement, at + 5 + count)
            }
            StatementKind::Case => {
                let &[_, hypotheses, rest, _, motive] = self.words.get(at..at + 5)? else {
                    return None;
                };
                let (default, pairs, names) = read_arms(self.words, at + 5, self.offsets)?;
                let rest = rest as usize;
                let &[constructor, 0] = pairs.get(2 * rest..2 * rest + 2)? else {
                    return None;
                };
                let types = names + count;
                let next = types + hypotheses as usize;
                let take = Take {
                    scrutinee: Inferable::known(term(at + 3)?),
                    motive: self.offsets.branch(motive, at + 4)?,
                    branches: Branches {
                        words: pairs,
                        offsets: self.offsets.from(at + 7),
                        rest: Some(rest),
                    },
                    default,
                    rest: Rest {
                        constructor: ConstructorNumber(constructor),
                        names: BranchNames {
                            words: self.words.get(names..types)?,
                        },
                        hypotheses: Terms {
                            words: self.words.get(types..next)?,
                            offsets: self.offsets.from(types),
                        },
                    },
                };
                (SequenceStatement::Case(take), next)
            }
        };
        Some((statement, StatementCursor(next as u32)))
    }

    /// The cursor that has a word, as `StatementCursor::word` gave it.
    #[must_use]
    pub fn at(self, word: u32) -> StatementCursor {
        StatementCursor(word)
    }

    pub fn iter(self) -> impl Iterator<Item = SequenceStatement<'t>> {
        let mut cursor = self.start();
        std::iter::from_fn(move || {
            let (statement, next) = self.read(cursor)?;
            cursor = next;
            Some(statement)
        })
    }
}

/// The branches of a case, each with the number of its constructor, in
/// the order of the numbers: the pairs of the record of its arms
/// (`read_arms`), but the rest's, which holds no branch.
#[derive(Clone, Copy, Debug)]
pub struct Branches<'t> {
    pub(crate) words: &'t [u32],
    /// The offset of the branch of the pair `index` is at `2 * index +
    /// 1`, beside the words of the pairs.
    pub(crate) offsets: Offsets<'t>,
    /// The pair of the rest, of a statement.
    pub(crate) rest: Option<usize>,
}

impl Branches<'_> {
    fn pairs(self) -> usize {
        self.words.len() / 2
    }

    fn at(self, index: usize) -> Option<Branch> {
        if self.rest == Some(index) {
            return None;
        }
        self.offsets
            .branch(self.words[2 * index + 1], 2 * index + 1)
    }

    /// How many constructors have a branch.
    #[must_use]
    pub fn len(self) -> usize {
        self.pairs() - usize::from(self.rest.is_some())
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// The branch of the constructor of a number. O(log branches).
    #[must_use]
    pub fn get(self, number: ConstructorNumber) -> Option<Branch> {
        let (mut low, mut high) = (0, self.pairs());
        while low < high {
            let middle = (low + high) / 2;
            match self.words[2 * middle].cmp(&number.0) {
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
                std::cmp::Ordering::Equal => return self.at(middle),
            }
        }
        None
    }

    /// Each branch with the number of its constructor, in order.
    pub fn iter(self) -> impl Iterator<Item = (ConstructorNumber, Branch)> {
        (0..self.pairs()).filter_map(move |index| {
            self.at(index)
                .map(|branch| (ConstructorNumber(self.words[2 * index]), branch))
        })
    }

    /// Whether the pairs are in the order of their numbers, one for each
    /// number, and each holds a branch but the rest's: what a block read
    /// from bytes is refused for where it is not (`store.rs`,
    /// `sequence_stands`). O(the pairs).
    pub(crate) fn stand(self) -> bool {
        let increasing =
            (1..self.pairs()).all(|index| self.words[2 * index - 2] < self.words[2 * index]);
        increasing
            && (0..self.pairs())
                .all(|index| (self.rest == Some(index)) == (self.words[2 * index + 1] == 0))
    }
}

/// The binders of a function or of a function type.
#[derive(Clone, Copy, Debug)]
pub struct Binders<'t> {
    pub(crate) words: &'t [u32],
    /// Two offsets for each binder: its type, then its default.
    pub(crate) offsets: Offsets<'t>,
}

impl Binders<'_> {
    #[must_use]
    pub fn len(self) -> usize {
        self.words.len() / 3
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.words.is_empty()
    }

    #[must_use]
    pub fn get(self, index: usize) -> Binder {
        let words = &self.words[index * 3..index * 3 + 3];
        crate::store::unpack_binder(
            self.offsets.term(words[0], 2 * index),
            Id::from_word(words[1]),
            words[2],
            self.offsets.of(2 * index + 1),
        )
    }
}

/// The names a branch binds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BranchNames<'t> {
    pub(crate) words: &'t [u32],
}

impl BranchNames<'_> {
    #[must_use]
    pub fn len(self) -> usize {
        self.words.len()
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.words.is_empty()
    }

    #[must_use]
    pub fn get(self, index: usize) -> Option<Name> {
        Id::from_word(self.words[index])
    }
}

/// What a block states of a site beside its terms. A mention of another
/// block notes its import at its site, and so does a value a proposer
/// offers, which no term writes (`TermBuilder::mention_read_at`); a site
/// read under a mention of another block is a path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OfSite {
    /// The site of this block it stands under and the site of the block
    /// mentioned there, for a site that is a path.
    pub path: Option<(Site, Site)>,
    /// The slot of the imports the mention at the site names; none where
    /// no mention of another block is noted there.
    pub mentioned: Option<Import>,
}

/// Where terms are read: a builder or a frozen block.
pub trait Read {
    /// What an unknown is here.
    type Unknown: Copy + Eq + Ord + std::hash::Hash + std::fmt::Debug;

    fn form(&self, term: Term) -> Form<'_, Self::Unknown>;

    fn branch_form(&self, branch: Branch) -> BranchForm<'_>;

    /// The text of a name of a binder or of a branch.
    fn text(&self, name: Name) -> &str;

    /// The binders around a term it can see: up to the binder its
    /// outermost free variable names, and none for a closed term. O(1).
    fn free_range(&self, term: Term) -> crate::Depth;

    /// Whether a term names no binder around it. O(1).
    fn is_closed(&self, term: Term) -> bool {
        self.free_range(term) == crate::Depth::OUTERMOST
    }

    /// The form of a term without its parts: a read that tells no two
    /// terms of one form apart. O(1).
    fn tag(&self, term: Term) -> crate::store::Tag;

    /// The value an unknown was given, a term under the binders it was
    /// made under; none while it is open. A frozen block holds none.
    fn solution(&self, unknown: Self::Unknown) -> Option<Term>;

    /// The class of a term, read by its form (`inferable.rs`): the term
    /// as one whose type the rules find, or given back where they only
    /// check it. O(the statements of the sequences down its results).
    ///
    /// # Errors
    ///
    /// The term, where it only checks.
    fn inferable(&self, term: Term) -> Result<Inferable, Term> {
        crate::inferable::inferable(self, term)
    }

    /// What a member is, once it is declared.
    fn declaration(&self, member: Member) -> Option<Declaration>;

    /// The constructors of a former, in their order.
    fn constructors(&self, former: Member) -> &[Member];

    /// The height of a definition: one more than the greatest height of the
    /// definitions of other blocks its body mentions. Conversion unfolds
    /// the higher of two definitions first.
    fn height(&self, member: Member) -> u32;

    /// What the block states of a member beside its terms. A builder
    /// answers what was stated so far.
    fn stated(&self, member: Member) -> Option<&Stated>;

    /// Whether a definition is stated to be an action; none where
    /// whoever writes the block has not decided it yet. A frozen block
    /// states it of every definition.
    fn acts(&self, member: Member) -> Option<Acts> {
        Some(self.stated(member).map_or(Acts::No, |stated| stated.acts))
    }

    /// How a definition is stated to end. A builder answers none until
    /// the cycle of the definition is closed.
    fn termination(&self, member: Member) -> Option<&Termination> {
        self.stated(member)
            .and_then(|stated| stated.termination.as_ref())
    }

    /// Where a member was written.
    fn written(&self, member: Member) -> Option<Written>;

    /// Whether a member is stated to give a proof at any arguments: a
    /// definition or a declared member whose result is a proposition, or
    /// a constructor of one. Such a definition never unfolds, and two
    /// values it gives convert (`language/theory.md`, Conversion and
    /// equality).
    fn gives_proof(&self, member: Member) -> bool {
        self.stated(member).is_some_and(|stated| stated.gives_proof)
    }

    /// The `n` of `budget(n)` a member is stated to be checked within:
    /// 1 where none is stated.
    fn budget(&self, member: Member) -> u64 {
        self.stated(member)
            .and_then(|stated| stated.budget)
            .map_or(1, std::num::NonZeroU64::get)
    }

    /// Whether a definition is stated to unfold only where its arguments
    /// are closed (`language/theory.md`, Conversion and equality).
    fn only_when_closed(&self, member: Member) -> bool {
        self.stated(member)
            .is_some_and(|stated| stated.only_when_closed)
    }

    /// The name of the language a member is stated to be.
    fn known(&self, member: Member) -> Option<Known> {
        self.stated(member).and_then(|stated| stated.known)
    }

    /// What the block states of a site beside its terms, whole: a reader
    /// that writes the site again takes every part at once.
    fn of_site(&self, site: Site) -> OfSite;

    /// The `max` a defined site stands at (`levels.rs`). A builder defines
    /// none.
    fn defined(&self, site: Site) -> Option<&[crate::levels::Atom]>;
}

/// A reader read through a reference reads as the reader.
impl<R: Read + ?Sized> Read for &R {
    type Unknown = R::Unknown;

    fn solution(&self, unknown: Self::Unknown) -> Option<Term> {
        (**self).solution(unknown)
    }

    fn form(&self, term: Term) -> Form<'_, Self::Unknown> {
        (**self).form(term)
    }

    fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
        (**self).branch_form(branch)
    }

    fn text(&self, name: Name) -> &str {
        (**self).text(name)
    }

    fn free_range(&self, term: Term) -> crate::Depth {
        (**self).free_range(term)
    }

    fn tag(&self, term: Term) -> crate::store::Tag {
        (**self).tag(term)
    }

    fn declaration(&self, member: Member) -> Option<Declaration> {
        (**self).declaration(member)
    }

    fn constructors(&self, former: Member) -> &[Member] {
        (**self).constructors(former)
    }

    fn height(&self, member: Member) -> u32 {
        (**self).height(member)
    }

    fn stated(&self, member: Member) -> Option<&Stated> {
        (**self).stated(member)
    }

    fn acts(&self, member: Member) -> Option<Acts> {
        (**self).acts(member)
    }

    fn termination(&self, member: Member) -> Option<&Termination> {
        (**self).termination(member)
    }

    fn written(&self, member: Member) -> Option<Written> {
        (**self).written(member)
    }

    fn gives_proof(&self, member: Member) -> bool {
        (**self).gives_proof(member)
    }

    fn budget(&self, member: Member) -> u64 {
        (**self).budget(member)
    }

    fn only_when_closed(&self, member: Member) -> bool {
        (**self).only_when_closed(member)
    }

    fn known(&self, member: Member) -> Option<Known> {
        (**self).known(member)
    }

    fn of_site(&self, site: Site) -> OfSite {
        (**self).of_site(site)
    }

    fn defined(&self, site: Site) -> Option<&[crate::levels::Atom]> {
        (**self).defined(site)
    }
}

/// Where the slots of a block's imports are read for as long as the
/// blocks it imports are held (`'s`): a block shared that long, or a
/// builder, whose one table holds each block so. O(1) a slot.
pub trait Imports<'s> {
    /// The block and the member a slot of the imports names.
    fn imported(&self, import: crate::Import) -> (&'s std::sync::Arc<crate::Block>, Member);
}

impl<'s> Imports<'s> for &'s crate::Block {
    fn imported(&self, import: crate::Import) -> (&'s std::sync::Arc<crate::Block>, Member) {
        let block: &'s crate::Block = self;
        block.imported(import)
    }
}

impl<'s> Imports<'s> for crate::TermBuilder<'s> {
    fn imported(&self, import: crate::Import) -> (&'s std::sync::Arc<crate::Block>, Member) {
        crate::TermBuilder::imported(self, import)
    }
}
