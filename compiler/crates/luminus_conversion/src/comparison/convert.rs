//! Conversion: whether two values are one, up to computation.
//!
//! It answers equal, apart, or blocked, and calls no one: what it cannot
//! decide it gives back as pairs (`undecided.rs`), and whoever runs the
//! rules solves from them. **A difference is made in one place**
//! (`Check::different`, the only maker of `No`): each turn of the
//! comparison of a pair begins a reading, and a difference found where
//! that reading met an unknown not solved yet is the pair of the turn,
//! blocked on the unknown, since its solution may make the two one
//! (Agda's `blockOnError`, `TypeChecking/Reduce.hs`). The region notes each
//! unknown a read meets where it needs its value (`Region::met`), so no
//! rule says by hand that it waited. A turn is one pair: `(?a, 1)`
//! against `(2, 3)` differs, since the pair that differs read nothing
//! open. A rule outside conversion that answers a difference begins its
//! reading itself (`different_since`). Cost: two loads where a turn
//! begins and one comparison where a difference is made; the rules'
//! own run has no unknown and notes none.
//!
//! The order of work:
//!
//! 1. The same value is equal, and so is a pair found equal before in this
//!    check: O(1).
//! 2. Two calls of one definition are compared as written, arguments
//!    against arguments, with nothing opened and no unknown solved. If
//!    that shows them equal they are. If not, both are opened and compared
//!    with every definition opened from there on, so no part is tried as
//!    written twice: at most twice the work of the opened comparison
//!    (smalltt, `src/Unification.hs`, the states `Rigid`, `Flex`, `Full`).
//! 3. Of two different definitions the one of greater height is opened,
//!    and both at equal heights (Lean, `reducibility_hints` in
//!    `src/kernel/declaration.h`).
//! 4. A side whose head is an unsolved unknown makes the pair blocked on
//!    it, the other side as found, a call as the call; the comparison goes
//!    on with the other pairs, so one that is apart decides. Where that
//!    side is a reading stuck on the unknown, as a `match` of it, and the
//!    other opens to a reading stuck on the same one, the two are
//!    compared opened, as Agda compares two terms both blocked once
//!    reduced (`TypeChecking/Conversion.hs`, `compareAtom`): one step of
//!    weak head more, where the pair would be blocked.
//!
//! The question of where two types differ (`blocked_beside`) is this
//! comparison with another type of difference (`undecided.rs`,
//! `Difference`): a loop over pairs that must all hold goes on past a
//! pair apart, and a spine goes on along its parts only where the two
//! are of one shape (`spines_compared`). Everything else is the same
//! text, with the same answer.
//!
//! The pairs found equal are a set, not a union of classes. Under a bound
//! conversion is not transitive in what it finishes, so a closure would
//! make an answer depend on the order of the questions (Lean,
//! `src/kernel/type_checker.h`, the comment on its caches). A pair is kept
//! because a local is never used for two variables and a solved unknown
//! stays solved, with what its comparison read (`answers.rs`); a
//! comparison that is given up takes its pairs with it
//! (`Check::rollback`). A pair decided in its own turn is not kept: it
//! costs what a lookup does, and on the base of the library half the
//! pairs equal are so and few are asked again. The key is the pair in its direction, and a fit is
//! another key than a conversion, so no answer follows which side was
//! written first (Lean's issue 15706 is an unordered key over a comparison
//! that is not symmetric). Another way of comparing than conversion would
//! keep its pairs apart.
//!
//! **The machine.** Conversion is one loop over a stack of its own, in
//! the heap (`Check::machine`, `Rest`), as evaluation is (`evaluate.rs`,
//! `Pending`): a pair asked is a turn pushed, and a rule that compares
//! several pairs (the arguments of two calls, the binders of two function
//! types, the fields under eta, what two cases read, the levels of
//! two spines, the rows of two equalities) pushes what it does once a pair
//! is answered, a `Rest` with its cursor and the answer so far, and asks
//! the pair. The last pair of a turn is the turn's next pair, not a pair
//! asked, so a long chain of constructors is one turn. Nothing of
//! conversion nests on the stack of the thread, and a value nested a
//! hundred thousand deep through any of its fields is compared as one
//! nested through its last. A question conversion asks of another rule
//! is that rule's (the class of a type, the type of a value that waits,
//! a cast opened by its rules), and may run the machine again inside a
//! step; so does a comparison tried as written, once.
//!
//! The stack is taken last in, first out, which is the order of the
//! recursion it replaces: a pair is answered only once every pair asked
//! after it is. So everything a pair's comparison read lies between where
//! its reading began and its answer, a span of what the region notes
//! (`value.rs`, Readings), and the turn alone holds where its answer goes
//! (`Turn`, its first pair and its start). An order that took the pairs
//! of two turns by turns would put what one read in the span of the
//! other: an answer kept with more than it read, and a difference
//! blocked on an unknown its turn never met, which is another answer.
//! The pairs of a comparison of several are taken first to last, and
//! that order is the rule's: they are a telescope. The sides of two
//! equalities are of one type once the types are one, an argument of a
//! call is typed by the arguments before it, the value of a cast by its
//! type `from`, a branch of a `match` by its motive. A later pair is
//! asked only where the pairs before it hold or are blocked, so two
//! values of two types are never compared: taken last first, `a: u8`
//! against `natural(a)` beside `Equal(a, 7)` against
//! `Equal(natural(a), 7)` runs to the bound of steps where the types,
//! apart, answer at once.
//!
//! Time: the nodes of the two values it reads, each pair of values with a
//! node once in a check, and for two values that wait the steps of their
//! heads and one elimination for each level of their spines
//! (`opened_side`, `Region::stuck`). Space: one entry for each such pair
//! found equal, and one rest on the stack of the machine for each pair
//! waited on at one time, at most the depth of the two values.
//!
//! A definition whose body is not written yet does not open: two calls of
//! it are compared by their arguments, and it differs from anything else.
//! Asked at last (`Check::at_last`), as a checker asks when a
//! definition ends, two calls of one definition whose opened forms wait on
//! an unknown are compared by their arguments, which may solve it
//! (`language/syntax.md`, Unification). Whoever asks it gives the
//! comparison up when it does not answer equal.
//!
//! **Fit.** A type found fits a type expected (`conversion_fit`) where the
//! two convert, but that a sort of the first is at a level at most that
//! of the other, a function type fits by its result, and a `type` by its
//! covariant levels: the direction is kept along those and nowhere else,
//! as Rocq's `CUMUL` beside `CONV` (`kernel/conversion.ml`). Two sorts
//! that convert are at one level. Two mentions of one member are one
//! where their arguments are one and whoever runs the rules says their
//! levels are (`level.rs`); what a comparison tried as written kept of
//! levels goes with it where it does not answer.
//!
//! Two functions are compared under their binders, two function types
//! and two tuple types binder by binder with the marks, two tuples field
//! by field. Arithmetic and the rules of computation are not here yet.
//!
//! **Proofs and tokens** (`language/theory.md`, Conversion and equality).
//! Two proofs of one proposition convert, and two values of any type of
//! one value: a token whose former states an instance of `OneValue`, a
//! record of such fields, a function type into one. Whether a type has
//! one value is the walk of the judgment `OneValue` with no fact
//! (`judgment.rs`, `one_value_type`), the one reader of it, which the cut
//! and the mend ask too. It reads no fact in scope: conversion that read
//! hypotheses would be equality reflection, as Lean's
//! `isDefEqUnitLike`, Agda's singleton records and Rocq's `SProp` decide
//! by structure and declaration alone. After the test of one value and
//! before anything is opened, two values that are both known to be such
//! are equal (`single`): a variable by the walk of its type, which is
//! kept; what a member stated to give a
//! proof gives; a call or a field of one of those, by one bit of the
//! neutral. Lean runs its test at the same place and pays an inferred
//! type (`is_def_eq_proof_irrel`, before any reduction since PR #15103);
//! Rocq reads a mark stored on every binder (`kernel/conversion.ml`,
//! `relevanceops.ml`). Here the answer is a bit on a node that exists
//! and a class in a memo. A definition that gives a proof never unfolds,
//! and an argument at a position declared of a proposition is not
//! compared and so never forced (`skipped_positions`), unless it is an
//! unknown the comparison could solve. A proof with no bit, as a `match`
//! that waits, is told last, by its type (`unless_one_value`). What
//! makes it sound: a proposition is told by its sort, which substitution
//! keeps; no term of a proposition is reduced; and what is read out of a
//! proof is what rule 4 allows (`case_on_proof.rs`). Cost: O(1) for each
//! pair of proofs, whatever their size.
//!
//! **Two `match`es that wait** are one where the values they wait on
//! convert and they agree on what their term reads of its environment,
//! a variable read only through fields at those fields (`reads.rs`); two
//! of two terms where their motives and branches are one under the same
//! new variables, but that a pair of the same two terms met again inside
//! its own branches is not one (`matches_begin`): a branch that calls its
//! function opens two more `match`es there, and the comparison would
//! never end. A `match` on a proof is its branch once its indices convert
//! (`case_on_proof.rs`).
//!
//! A `match` that waits is compared as it stands, over the value it was
//! given, and not opened (`waiting_match`): its weak head is the same
//! `match` over that value opened, so opening it says nothing more and
//! loses the value as written. `match pick(b) + 0` and `match pick(b)`
//! then wait on `pick(b) + 0` and `pick(b)`, which the reading of numbers
//! makes one, where opened they wait on the body of the sum, which is no
//! number. Lean's `whnfCore` leaves a stuck matcher as written so, and
//! `isDefEq` compares two by their discriminants. Its other side is
//! opened in its place. Cost: the weak head of each side with a case in
//! it, which the old order took for the side it opened, kept for the
//! neutral (`compared_head`); and one turn for each pair of such
//! `match`es, which compares the two values they were given.
//!
//! **Equalities and casts.** Two `Equal`s are compared as written, and
//! by what each stands for where that would say they differ
//! (`equality.rs`). A `cast` at the head of a value is opened by its
//! rules before anything around it (`cast.rs`); two casts that wait are
//! compared by their two types and their value, and never by their
//! proof.
//!
//! **Held definitions** (`#[unfolds_only_when_closed]`, `language/theory.md`,
//! Conversion and equality). The machine opens a call of one only where
//! its arguments are closed as they stand (`State::closed_as_they_stand`).
//! A rule that compares opens it where they are closed once computed
//! (`Check::is_closed`), keeping its weak head, since it reads nothing
//! but what is closed; and against a value of another head whatever its
//! arguments, a step it does not keep (`held_step`), as Lean's lazy delta
//! opens a definition against another; but not against a value the
//! reading of numbers reads (`is_arithmetic`): there a held call on open
//! arguments is an atom, compared as the linear forms are
//! (`language/theory.md`, Arithmetic), and one whose arguments hold an
//! unknown not solved yet waits on it (`held_against_number`), since it
//! may be closed once the unknown is. Two calls of one held definition on
//! open arguments are compared by their arguments, as two calls of a
//! declared function are. Lean's `Nat.reduceBin` takes a step on literals
//! only, guarded by a bit that says a term has no free variable; here the
//! guard is the walk of the arguments, O(their size), since a value holds
//! no such bit.
//!
//! **Bindings.** A binding, a local that has a value, is compared as a
//! definition is: as written first, and opened where that does not show
//! the two equal. A binding is opened before a definition, and of two
//! bindings the one bound later, which may hold the other.
//!
//! **Eta** (`language/theory.md`, Conversion and equality) stands where
//! the answer would otherwise be that the two differ, so it costs nothing
//! to a comparison that succeeds without it:
//!
//! - a function against a value that waits: both at new variables;
//! - a constructor of a `type` of one constructor, or a tuple, against a
//!   value that waits: field by field against the projections of that
//!   value, once the type of the value is seen to be the record of the
//!   constructor or a tuple type of as many fields (the guard of Lean's
//!   `try_eta_struct_core`, `src/kernel/type_checker.cpp`; Rocq expands
//!   the same pair, `eta_expand_ind_stack` in `kernel/conversion.ml`).
//!   Unlike Lean, a record that mentions itself has this rule too: it
//!   descends the constructor, so it ends;
//! - two values that wait and differ: equal where their type has one
//!   value, a record all of whose fields have one value, or a function
//!   type into one (Lean's `is_unit_like`, there; Agda's
//!   `isSingletonRecordModuloRelevance`). A record met again inside its
//!   own fields is not counted as having one value, which ends the test.
//!
//! The type of a value that waits is the type of its head, then one step
//! for each elimination: O(the eliminations) the first time, kept for the
//! neutral, O(1) after.
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Region::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use luminus_terms::Read as _;
use luminus_terms::Unknown;
use luminus_terms::{Declaration, Kinded, Known, OneKind, Term};
use luminus_work::for_rules::WorkForRules;

use crate::arithmetic::number_layers::Cancelled;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::{Beside, Blocked, Difference, Side, Undecided};
use crate::layer::Converting;
use crate::reduction::spine::{DefinitionCalled, Spine, Stepped};
use crate::types::walk::Shape;
use luminus_work::run::{Refusal, Wrong};

use crate::layer::Aside;
use crate::value::{
    Addressed, Arguments, Blocking, Closure, Elimination, Environment, Global, Head, ListItems,
    LiteralNode, Local, Neutral, Value,
};
use luminus_work::layer::Nesting;

/// That two values differ whatever is solved later: only
/// `Check::different_since` makes one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct No {
    made: (),
}

/// How two values compare as they stand, solving nothing
/// (`Check::compared_as_it_stands`). A comparison that met an unknown
/// not solved yet says so, with each unknown its pairs wait on, so no
/// asker can read "not known yet" as "apart": what it does there is its
/// own to say.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AsItStands {
    Equal,
    /// They differ whatever is solved later (`No`).
    Apart,
    /// The pairs it could not decide wait on these unknowns, in the order
    /// conversion met them.
    Waits(Vec<Unknown>),
}

/// What a reading rested on that may change (`Check::rests_on`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RestsOn {
    /// It read what a refinement in force gave.
    pub refined: bool,
    /// An unknown it met where it needed its value, not solved yet: its
    /// answer may change once the unknown is.
    pub unknown: Option<Unknown>,
}

/// A mark of what a comparison that is tried keeps (`trial`): the facts
/// about levels, the pairs found equal and the unknowns met. Moved into
/// the one `give_up` or `passed_over` that takes them back, or dropped
/// where the comparison's answer stands.
struct Trial {
    facts: Option<luminus_levels::Mark>,
    pairs: crate::answers::AnswersMark,
    met: crate::value::MetMark,
}

/// The turn of conversion in work (`compare_pairs`): its reading, its
/// pair and whether the left side is to fit the right, and whether it
/// compares as written, where a difference only says that the two are not
/// shown one.
#[derive(Clone, Copy)]
pub struct Comparing {
    start: crate::value::ReadingStart,
    as_written: bool,
    left: Value,
    right: Value,
    fit: bool,
}

/// What the comparisons in work stand inside of, which a checkpoint
/// keeps by a copy.
#[derive(Clone, Default)]
pub struct Comparisons {
    /// Whether two calls of one definition that wait are compared by their
    /// arguments (`Check::at_last`).
    pub at_last: bool,
    /// How many comparisons that set levels aside are in work
    /// (`Check::levels_aside`).
    pub levels_aside: u32,
    /// The pairs of equalities of types whose rows a comparison is
    /// inside of, the outermost first (`compare_equalities`).
    pub rows_in_work: Vec<[Value; 2]>,
    /// How many rows of equalities a comparison is inside of.
    pub rows_depth: u32,
    /// The pairs of the terms of two cases whose arms a comparison is
    /// inside of (`cases_begin`).
    pub matches_in_work: Vec<[(crate::value::Instance, luminus_terms::Term); 2]>,
}

/// One more comparison that sets levels aside for the extent of a walk
/// (`luminus_structures`, `setting.rs`, `Check::levels_aside`): the
/// count that stood is put back after. The machine of conversion counts
/// those its rests hold itself, since a rest is no walk on the stack
/// (`run`). O(1).
pub struct LevelsAside;

impl<'s, L: crate::layer::ConvertingLayer<'s>> luminus_structures::setting::Setting<L>
    for LevelsAside
{
    /// The count that stood.
    type Before = u32;

    fn put(self, check: &mut L, _: luminus_structures::setting::Bracket) -> u32 {
        let comparisons = &mut check.converting().comparisons;
        let before = comparisons.levels_aside;
        comparisons.levels_aside = before + 1;
        before
    }

    fn put_back(before: u32, check: &mut L, _: luminus_structures::setting::Bracket) {
        check.converting().comparisons.levels_aside = before;
    }
}

/// A side of two values that wait, opened for their comparison
/// (`Check::side_opened`).
#[derive(Clone, Copy)]
enum Opened {
    /// Opened to this value.
    To(Value),
    /// A `match` that waits, compared as it stands (`waiting_match`).
    Waits,
    /// Nothing opens it.
    Not,
}

impl Opened {
    fn value(self) -> Option<Value> {
        match self {
            Self::To(value) => Some(value),
            Self::Waits | Self::Not => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Definitions are opened as needed, and two calls of one definition
    /// are first tried as written.
    Lazy,
    /// Nothing is opened and no unknown solved: equal, or not shown.
    AsWritten,
    /// Every definition is opened.
    Opened,
}

/// What a step of conversion comes to (`Check::machine`).
enum Step<A = No> {
    /// The answer of what was asked last: the turn on top of the stack
    /// ends with it, or the rest on top is taken up with it.
    Answer(Conversion<A>),
    /// The answer is that of another pair, in the same turn, with
    /// `before` holding too. `keeps` says the pair is the one asked,
    /// opened: it is compared in the direction the first was.
    Pair {
        before: Conversion<A>,
        left: Value,
        right: Value,
        mode: Mode,
        keeps: bool,
    },
    /// A pair compared in a turn of its own. Its answer goes to the rest
    /// on top of the stack; where a turn is on top, it is that turn's
    /// answer.
    Ask {
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    },
}

/// The turns of one pair asked (`Check::turn`): the pair in work, what
/// the turns before it answered, and the key its answer goes to. The
/// reading of the answer began at `start`: everything compared until
/// the turn ends lies between, since the machine takes a pair up only
/// once every pair asked after it is answered.
#[derive(Clone, Copy)]
struct Turn<A> {
    left: Value,
    right: Value,
    mode: Mode,
    fit: bool,
    answer: Conversion<A>,
    /// The pair asked, as it was first found: the key its answer goes
    /// to where it is equal.
    first: Option<crate::value::Pair>,
    start: crate::value::ReadingStart,
    /// The steps left where the turn began.
    steps: u64,
    /// A pair compared with its levels aside says nothing of levels.
    keeps_pairs: bool,
    /// The arithmetic is asked of the first pair with a head it reads,
    /// and not again of the pairs that come of it.
    linear_asked: bool,
    /// The turn in work where this one began, back in work once it ends.
    outer: Option<Comparing>,
}

/// The places of `count` pairs, taken first to last: the pairs of a
/// comparison of several are a telescope (the top of the module).
#[derive(Clone, Copy)]
struct Cursor {
    taken: u32,
    count: u32,
}

impl Cursor {
    fn new(count: u32) -> Self {
        Self { taken: 0, count }
    }

    /// The next place, none once every one is taken.
    fn next(&mut self) -> Option<u32> {
        if self.taken == self.count {
            return None;
        }
        self.taken += 1;
        Some(self.taken - 1)
    }
}

/// What a rule of conversion does once a pair it asked is answered: an
/// entry of the stack of the machine. Each holds what its rule held
/// across the pair, and the answer of the pairs it compared so far.
enum Rest<A> {
    Turn(Turn<A>),
    /// Two runs of arguments, a pair at a time.
    Arguments(ArgumentsRest<A>),
    /// Two function types or tuple types, binder by binder, then the
    /// results and the kinds.
    Binders(BindersRest<A>),
    /// Two telescopes, binder by binder, then the results.
    Telescopes(TelescopesRest<A>),
    /// The sides of two equalities, with the rows found where they are
    /// compared inside rows: the largest rest, and a rare one.
    Sides(Box<SidesRest<A>>),
    /// The rows of two equalities, in work: `of_types` says the pair is
    /// one of `rows_in_work`.
    Rows {
        of_types: bool,
    },
    /// A pair compared with its levels aside (`levels_aside`).
    LevelsAside,
    /// Two values that wait on one head, compared as written: their
    /// spines, then the mentions of the definition at their head.
    Written {
        left: Value,
        right: Value,
    },
    /// Two values that wait and differ as written: equal where their
    /// type has one value.
    UnlessOneValue {
        waiting: Value,
    },
    /// Two values that wait and that neither opens: a cast between two
    /// function types answers by eta where they differ as written.
    Unopened {
        left: Value,
        right: Value,
        mode: Mode,
    },
    /// Two values of one head, opened: at last, the two are one where
    /// their arguments are.
    Opened {
        left: Value,
        right: Value,
    },
    /// What the arguments of two values of one head answered at last,
    /// beside the answer of the two opened.
    AtLast {
        opened: Conversion<A>,
    },
    /// A level of two spines of one shape so far.
    Spine(SpineRest<A>),
    /// What two cases of one term read of their environments.
    Reads(ReadsRest<A>),
    /// Two cases of two terms, arm by arm.
    Arms(ArmsRest<A>),
    /// The two types and the value of two casts.
    Casts(CastsRest<A>),
    /// The fields of a constructor or a tuple against those of a value
    /// that waits (eta); the last is a pair of the turn.
    Eta(EtaRest<A>),
}

/// What is done once the arguments of two runs are compared.
enum ArgumentsThen {
    /// Their answer is the answer.
    Answer,
    /// The pair at this place is the next pair of the turn.
    Last(u32),
    /// The two mentions they are given to are one beside them; what
    /// was tried is given up where they differ.
    Mentions {
        left: crate::value::RigidNode,
        right: crate::value::RigidNode,
        fit: bool,
        trial: Trial,
    },
}

struct ArgumentsRest<A> {
    left: Arguments,
    right: Arguments,
    cursor: Cursor,
    mode: Mode,
    skipped: Option<u32>,
    answer: Conversion<A>,
    then: ArgumentsThen,
}

struct BindersRest<A> {
    left: crate::value::ClosureNode,
    right: crate::value::ClosureNode,
    count: usize,
    /// The binder in work, or `count` once the results are.
    position: usize,
    frames: [crate::value::Frame; 2],
    results: [Option<Term>; 2],
    /// The type of the binder in work, on the left.
    type_: Value,
    mode: Mode,
    fit: bool,
    /// The kinds are compared after the parts.
    kinds_after: bool,
    answer: Conversion<A>,
}

struct TelescopesRest<A> {
    pub left: crate::types::telescope::Telescope,
    pub right: crate::types::telescope::Telescope,
    results: bool,
    /// The type of the binder in work, on the left; none once the
    /// results are in work.
    parameter: Option<Value>,
    mode: Mode,
    answer: Conversion<A>,
}

/// What is done where the sides of two equalities do not answer.
enum SidesThen {
    /// The outermost pair: its rows are found and compared.
    Outer { left: Value, right: Value },
    /// Inside rows, where a row does not open: the rows found are
    /// compared.
    Inner {
        left: Value,
        right: Value,
        one: crate::types::equality::Equality,
        other: crate::types::equality::Equality,
        rows: (
            Option<crate::types::equality::Row>,
            Option<crate::types::equality::Row>,
        ),
    },
}

struct SidesRest<A> {
    one: crate::types::equality::Equality,
    other: crate::types::equality::Equality,
    cursor: Cursor,
    same: bool,
    trial: Trial,
    mode: Mode,
    written: Conversion<A>,
    then: SidesThen,
}

/// Where a level of two spines stands.
#[derive(Clone, Copy)]
enum SpineAt<A> {
    /// What the two eliminate is compared as two values.
    Value,
    /// The two heads are compared.
    Heads,
    /// The level below is compared, and says once it is done whether
    /// it was of one shape.
    Below(Option<bool>),
    /// The eliminations of this level are compared, after what is below.
    Last { before: Conversion<A>, shaped: bool },
}

struct SpineRest<A> {
    left: crate::value::NeutralNode,
    right: crate::value::NeutralNode,
    mode: Mode,
    at: SpineAt<A>,
}

struct ReadsRest<A> {
    left: crate::value::ClosureNode,
    right: crate::value::ClosureNode,
    reads: crate::reads::TermReads,
    cursor: Cursor,
    mode: Mode,
    answer: Conversion<A>,
}

/// Two cases of two terms compared arm by arm: the motive at a new
/// value, each constructor named taken at its value over new fields, and
/// the default branch.
struct ArmsRest<A> {
    left: (Closure, u32),
    right: (Closure, u32),
    arms: Vec<(Compared, Value)>,
    cursor: Cursor,
    mode: Mode,
    answer: Conversion<A>,
}

/// An arm two cases are compared at: a branch each holds, the motive,
/// at the value, or the default, at none; or the case each takes at the
/// value of a constructor over so many fields.
#[derive(Clone, Copy)]
enum Compared {
    Branches([luminus_terms::Branch; 2], bool),
    Constructor(luminus_terms::ConstructorNumber, usize),
}

struct CastsRest<A> {
    pairs: [(Value, Value); 3],
    cursor: Cursor,
    mode: Mode,
    answer: Conversion<A>,
}

struct EtaRest<A> {
    fields: Arguments,
    /// The fields compared before the last, which is a pair of the turn.
    cursor: Cursor,
    waiting: Value,
    mode: Mode,
    answer: Conversion<A>,
}

type Answer<T> = Result<T, Wrong>;

impl<'s> Converting<'s> {
    /// Whether two values convert: equal, apart, or blocked on what it
    /// could not decide, which no one is asked to solve: the asker goes on
    /// from the pairs.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn conversion(&mut self, left: Value, right: Value) -> Result<Conversion, Wrong> {
        self.compare(left, right, Mode::Lazy)
    }

    /// `conversion`, asked by whoever drives the rules for its answer
    /// alone: the facts about levels it asks are answered and none is
    /// kept (`Check::levels_asked`).
    ///
    /// # Errors
    ///
    /// As `conversion`.
    pub fn conversion_asked(&mut self, left: Value, right: Value) -> Result<Conversion, Wrong> {
        self.levels_asked(|check| check.conversion(left, right))
    }

    /// Whether two values convert as they stand: an unknown one of them
    /// meets is not solved, and the two are then not known to be one.
    /// The rules' own question, where an unknown is the driver's and the
    /// rule waits or refuses on it; whoever drives the rules asks
    /// `compared_as_it_stands`, which tells an unknown met from apart.
    pub(crate) fn converts_as_it_stands(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
        Ok(self.atoms_compared(left, right)?.is_equal())
    }

    /// How two values compare as they stand, solving nothing: equal,
    /// apart, or waiting on the unknowns its pairs met (`AsItStands`).
    /// O(the comparison), and the pairs it left once more.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn compared_as_it_stands_asked(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<AsItStands, Wrong> {
        self.levels_asked(|check| check.compared_as_it_stands(left, right))
    }

    /// `compared_as_it_stands_asked`, for a rule: the facts about levels
    /// of two values that are one are kept.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn compared_as_it_stands(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<AsItStands, Wrong> {
        let trial = self.trial();
        let answer = self
            .compare(left, right, Mode::Lazy)
            .map(|answer| self.as_it_stands(answer));
        if !matches!(answer, Ok(AsItStands::Equal)) {
            self.give_up(trial);
        }
        answer
    }

    /// Whether two values convert as they stand with their levels aside,
    /// as `compared_levels_aside`, the rules' own question.
    pub(crate) fn converts_levels_aside(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
        self.levels_aside(|check| check.converts_as_it_stands(left, right))
    }

    /// `compared_as_it_stands` with their levels aside: whether they are
    /// one shape, as the sides of an equation are read, which is at every
    /// level (`Check::levels_aside`).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn compared_levels_aside(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<AsItStands, Wrong> {
        self.levels_aside(|check| check.compared_as_it_stands(left, right))
    }

    /// A conversion's answer as `AsItStands`: the unknowns of its pairs,
    /// read before anything that made them is given up.
    fn as_it_stands(&self, answer: Conversion) -> AsItStands {
        match answer {
            Conversion::Equal => AsItStands::Equal,
            Conversion::Apart(_) => AsItStands::Apart,
            Conversion::Blocked(blocked) => {
                let mut on: Vec<Unknown> = Vec::new();
                for pair in self.blocked_pairs(blocked) {
                    if !on.contains(&pair.on()) {
                        on.push(pair.on());
                    }
                }
                AsItStands::Waits(on)
            }
        }
    }

    /// How two atoms of a reading compare as they stand, solving
    /// nothing: equal, different, or waiting on an unknown
    /// (`reading.rs`).
    pub(crate) fn atoms_compared(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<Conversion, Wrong> {
        let trial = self.trial();
        let answer = self.compare(left, right, Mode::Lazy);
        if !matches!(answer, Ok(Conversion::Equal)) {
            self.give_up(trial);
        }
        answer
    }

    /// Whether a value is an occurrence of another, for a type written
    /// over the other: the value is a variable or waits, what a member
    /// with no body gives included, the two convert as they stand, and
    /// the value is no value of a type of one value. Conversion takes
    /// such a value as equal to any value that waits (`unless_one_value`),
    /// so it would occur wherever a value that waits stands, of its type
    /// or not: `s.below`, a proof in a field of a record, is no
    /// occurrence of a variable of `Natural`. Whether it is of one value
    /// is asked as conversion asks it (`waits_at_one_value`), and only
    /// where the two convert. O(the comparison), and for a value that
    /// converts O(its eliminations) the first time its type is found.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn occurs_as(&mut self, value: Value, of: Value) -> Result<bool, Wrong> {
        let forced = self.force(value)?;
        let waits = match forced {
            Value::Neutral(_) | Value::Local(_) => true,
            Value::Rigid(rigid) => {
                let global = self.state().region()[rigid].global();
                self.evaluating(|machine, work| machine.has_no_body(work, global))
            }
            Value::Sort(..)
            | Value::Constructed(_)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => false,
        };
        if !waits || !self.converts_as_it_stands(forced, of)? {
            return Ok(false);
        }
        Ok(!self.waits_at_one_value(forced)?)
    }

    /// Whether a type found fits a type expected: the two convert, but
    /// that a sort of the first is at a level at most that of the other,
    /// a function type fits by its result, and a `type` by its covariant
    /// levels (`language/theory.md`, Universes).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn conversion_fit(
        &mut self,
        found: Value,
        expected: Value,
    ) -> Result<Conversion, Wrong> {
        self.compare_towards(found, expected, Mode::Lazy, true)
    }

    /// Where a type found that does not fit a type expected differs
    /// from it, as whoever casts the one to the other asks it: the pairs
    /// the comparison of `conversion_fit` leaves blocked, past every pair
    /// apart, so that which pairs are given does not follow their order
    /// (`undecided.rs`, `Beside`). None where it leaves none. Nothing is
    /// solved, and what the comparison kept is given up where the two
    /// are not one, as `atoms_compared` gives it up. O(the nodes of the
    /// two types it reads, past the first pair apart as before it).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn blocked_beside(
        &mut self,
        found: Value,
        expected: Value,
    ) -> Result<Option<Blocked>, Wrong> {
        let trial = self.trial();
        let answer: Conversion<Beside> = self.compare_towards(found, expected, Mode::Lazy, true)?;
        if !answer.is_equal() {
            self.give_up(trial);
        }
        Ok(match answer {
            Conversion::Equal => None,
            Conversion::Blocked(blocked) => Some(blocked),
            Conversion::Apart(apart) => apart.beside(),
        })
    }

    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        self.compare_towards(left, right, mode, false)
    }

    /// Whether two values are one as they are written, with nothing
    /// opened and no unknown solved.
    pub(crate) fn as_written(&mut self, left: Value, right: Value) -> Answer<Conversion> {
        self.compare(left, right, Mode::AsWritten)
    }

    /// Whether two values are one as written, solving nothing: what the
    /// comparison kept goes where it does not show them one.
    pub(crate) fn one_as_written(&mut self, left: Value, right: Value) -> Answer<bool> {
        if left == right {
            return Ok(true);
        }
        let trial = self.trial();
        let answer: Answer<Conversion> = self.compare(left, right, Mode::AsWritten);
        let one = matches!(answer, Ok(Conversion::Equal));
        if !one {
            self.give_up(trial);
        }
        answer.map(|_| one)
    }

    /// Whether two types are one as written, their levels aside: what a
    /// comparison tried keeps goes where it does not show them one.
    pub(crate) fn one_shape_as_written(&mut self, left: Value, right: Value) -> Answer<bool> {
        let trial = self.trial();
        let one = self
            .levels_aside(|check| check.compare::<No>(left, right, Mode::AsWritten))?
            .is_equal();
        if !one {
            self.give_up(trial);
        }
        Ok(one)
    }

    /// Compares two values; `fit` says the left one is to fit the right
    /// one, and not to be it.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare_towards<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<A>> {
        self.run(|_, _| {
            Ok(Step::Ask {
                left,
                right,
                mode,
                fit,
            })
        })
    }

    /// Whether two values that wait on one head are one as written, as
    /// a rule of computation asks of a call against its left side.
    pub(crate) fn written_compared(&mut self, left: Value, right: Value) -> Answer<Conversion> {
        self.run(|check, rests| check.written_begins(rests, left, right, Mode::Lazy))
    }

    /// Whether two runs of arguments are one, pair by pair.
    pub(crate) fn arguments_compared(
        &mut self,
        left: Arguments,
        right: Arguments,
    ) -> Answer<Conversion> {
        self.run(|check, rests| {
            check.arguments_begin(
                rests,
                left,
                right,
                left.count(),
                Mode::Lazy,
                None,
                ArgumentsThen::Answer,
            )
        })
    }

    /// One run of the machine: what `begins` pushes and asks, to the
    /// answer of the whole. The turn in work where it began is in work
    /// again where it ends; where it is refused, what the rests set
    /// while their pairs ran (levels aside, the rows in work) is put
    /// back as it was.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn run<A: Difference>(
        &mut self,
        begins: impl FnOnce(&mut Self, &mut Vec<Rest<A>>) -> Answer<Step<A>>,
    ) -> Answer<Conversion<A>> {
        let outer = self.comparing;
        let levels_aside = self.comparisons.levels_aside;
        let rows_depth = self.comparisons.rows_depth;
        let rows_in_work = self.comparisons.rows_in_work.len();
        let matches_in_work = self.comparisons.matches_in_work.len();
        let mut rests = Vec::new();
        let answer = match begins(self, &mut rests) {
            Ok(step) => self.machine(&mut rests, step),
            Err(wrong) => Err(wrong),
        };
        self.comparing = outer;
        if answer.is_err() {
            self.comparisons.levels_aside = levels_aside;
            self.comparisons.rows_depth = rows_depth;
            self.comparisons.rows_in_work.truncate(rows_in_work);
            self.comparisons.matches_in_work.truncate(matches_in_work);
        }
        answer
    }

    /// The loop of conversion: a pair asked is a turn pushed, the next
    /// pair of a turn goes on in it, and an answer ends the turn on top
    /// or takes up the rest on top. Nothing nests on the stack of the
    /// thread: what a rule does once a pair is answered waits on the
    /// stack of rests.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn machine<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut step: Step<A>,
    ) -> Answer<Conversion<A>> {
        loop {
            step = match step {
                Step::Ask {
                    left,
                    right,
                    mode,
                    fit,
                } => {
                    let turn = self.turn_begins(left, right, mode, fit);
                    rests.push(Rest::Turn(turn));
                    self.holds(rests)?;
                    self.turn(rests)?
                }
                Step::Pair {
                    before,
                    left,
                    right,
                    mode,
                    keeps,
                } => {
                    let Some(Rest::Turn(turn)) = rests.last_mut() else {
                        return Err(Wrong::malformed());
                    };
                    turn.answer = self.and(turn.answer, before);
                    (turn.left, turn.right, turn.mode) = (left, right, mode);
                    turn.fit = turn.fit && keeps;
                    self.turn(rests)?
                }
                Step::Answer(answer) => match rests.pop() {
                    None => return Ok(answer),
                    Some(Rest::Turn(turn)) => Step::Answer(self.turn_ends(turn, answer)),
                    Some(rest) => self.resume(rests, rest, answer)?,
                },
            };
        }
    }

    /// The bytes the stack of the machine holds are bounded by those of
    /// the check (`Limits::space`), which no collection changes: a pair
    /// nested deeper than the bound allows is refused, never answered.
    fn holds<A>(&self, rests: &[Rest<A>]) -> Answer<()> {
        if rests.len().saturating_mul(size_of::<Rest<A>>()) > self.limits().space {
            return Err(Wrong::Bound(luminus_work::run::Budget::Space));
        }
        Ok(())
    }

    fn turn_begins<A>(&mut self, left: Value, right: Value, mode: Mode, fit: bool) -> Turn<A> {
        Turn {
            left,
            right,
            mode,
            fit,
            answer: Conversion::Equal,
            first: None,
            start: self.state_mut().values().reading_starts(),
            steps: self.state().steps_left(),
            keeps_pairs: self.comparisons.levels_aside == 0,
            linear_asked: false,
            outer: self.comparing,
        }
    }

    /// The turn on top of the stack, taken on to what it asks or
    /// answers.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn turn<A: Difference>(&mut self, rests: &mut Vec<Rest<A>>) -> Answer<Step<A>> {
        let at = rests.len().wrapping_sub(1);
        let Some(Rest::Turn(turn)) = rests.last() else {
            return Err(Wrong::malformed());
        };
        let mut turn = *turn;
        let step = self.turn_steps(rests, &mut turn);
        rests[at] = Rest::Turn(turn);
        step
    }

    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn turn_steps<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        turn: &mut Turn<A>,
    ) -> Answer<Step<A>> {
        loop {
            let (mut left, mut right, mode, fit) = (turn.left, turn.right, turn.mode, turn.fit);
            // Each turn is a reading of its own: a difference found in
            // it rests on what it read (`different`).
            self.comparing = Some(Comparing {
                start: self.state_mut().values().reading_starts(),
                as_written: mode == Mode::AsWritten,
                left,
                right,
                fit,
            });
            self.state_mut().step()?;
            left = self.evaluating(|machine, work| machine.force(work, left))?;
            right = self.evaluating(|machine, work| machine.force(work, right))?;
            if left == right {
                return Ok(Step::Answer(Conversion::Equal));
            }
            // Two values of a type of one value, before either is opened.
            if self.limits().tuning.shortcuts.single {
                // It only ends the turn: where it does not, what it read
                // is no part of the answer.
                let met = self.state().region().met_mark();
                if self.single(left)? && self.single(right)? {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.state_mut().values().unmet(met);
            }
            // A pair blocked on an unknown holds the other side as found,
            // which whoever solves it solves it with: a call stays the call.
            if mode == Mode::Opened
                && self.state().flexible(left).is_none()
                && self.state().flexible(right).is_none()
            {
                // A number is read before it is opened: its weak head, a
                // `match` of its definition stuck on a variable, is no
                // number the reading reads.
                if !turn.linear_asked && (self.is_arithmetic(left) || self.is_arithmetic(right)) {
                    turn.linear_asked = true;
                    let met = self.state().region().met_mark();
                    if self.linear_one(left, right, true)? == Some(true) {
                        return Ok(Step::Answer(Conversion::Equal));
                    }
                    self.state_mut().values().unmet(met);
                }
                (left, _) = self.compared_head(left)?;
                (right, _) = self.compared_head(right)?;
                if left == right {
                    return Ok(Step::Answer(Conversion::Equal));
                }
            }
            let pair = (left, right, fit);
            let kept = left.has_node() && right.has_node();
            if kept
                && self.limits().tuning.shortcuts.pairs
                && let Some(kept) = {
                    let (memos, work) = self.memos_and_writer();
                    memos
                        .pairs
                        .get(pair, |unknown| work.solution(unknown).is_none())
                }
            {
                self.state_mut().values().answer(kept);
                return Ok(Step::Answer(Conversion::Equal));
            }
            if kept && turn.keeps_pairs && turn.first.is_none() {
                turn.first = Some(pair);
            }
            if !turn.linear_asked && (self.is_arithmetic(left) || self.is_arithmetic(right)) {
                turn.linear_asked = true;
                // It only accepts: where it does not, what it read is no
                // part of the answer the turn goes on to find.
                let met = self.state().region().met_mark();
                if self.linear_one(left, right, mode != Mode::AsWritten)? == Some(true) {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.state_mut().values().unmet(met);
            }
            match self.compare_heads(rests, left, right, mode, fit)? {
                Step::Pair {
                    before,
                    left,
                    right,
                    mode,
                    keeps,
                } => {
                    turn.answer = self.and(turn.answer, before);
                    (turn.left, turn.right, turn.mode) = (left, right, mode);
                    turn.fit = fit && keeps;
                }
                step @ (Step::Answer(_) | Step::Ask { .. }) => return Ok(step),
            }
        }
    }

    /// A turn ends with what its last pair found. A pair decided in its
    /// own turn, with nothing nested and nothing opened, is decided again
    /// for what a lookup costs: it is not kept. Each turn is a step.
    fn turn_ends<A: Difference>(&mut self, turn: Turn<A>, found: Conversion<A>) -> Conversion<A> {
        let answer = self.and(turn.answer, found);
        let went_past_its_turn = turn.steps.saturating_sub(self.state().steps_left()) > 1;
        if let (Conversion::Equal, Some(pair)) = (&answer, turn.first)
            && went_past_its_turn
        {
            let reads = self.reads_since(turn.start);
            self.conversion_memos.pairs.keep(pair, (), reads);
        }
        self.comparing = turn.outer;
        answer
    }

    /// A rest taken up with the answer of the pair it asked.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn resume<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        rest: Rest<A>,
        answer: Conversion<A>,
    ) -> Answer<Step<A>> {
        match rest {
            Rest::Turn(_) => Err(Wrong::malformed()),
            Rest::Arguments(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return self.arguments_end(rest);
                }
                self.arguments_next(rests, rest)
            }
            Rest::Binders(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.position == rest.count || rest.answer.ends() {
                    return self.binders_end(rest);
                }
                let left_binder = self.state().binder(self.work(), rest.left, rest.position)?;
                let right_binder = self
                    .state()
                    .binder(self.work(), rest.right, rest.position)?;
                let marks = self.marks_one(left_binder.mark, right_binder.mark, rest.type_);
                let next = self.answer_of(marks)?;
                rest.answer = self.and(rest.answer, next);
                if rest.answer.ends() {
                    return self.binders_end(rest);
                }
                let local = self.state_mut().values().local(rest.type_);
                for frame in rest.frames {
                    self.state_mut()
                        .values()
                        .give_in_frame(frame, rest.position as u32, local);
                }
                rest.position += 1;
                self.binders_next(rests, rest)
            }
            Rest::Telescopes(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                let Some(parameter) = rest.parameter else {
                    return Ok(Step::Answer(rest.answer));
                };
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                let marks = (
                    self.next_binder(&rest.left)?.mark,
                    self.next_binder(&rest.right)?.mark,
                );
                let held = self.marks_one(marks.0, marks.1, parameter);
                let next = self.answer_of(held)?;
                rest.answer = self.and(rest.answer, next);
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                let variable = self.state_mut().values().local(parameter);
                self.give(&mut rest.left, variable)?;
                self.give(&mut rest.right, variable)?;
                self.telescopes_next(rests, rest)
            }
            Rest::Sides(mut rest) => {
                rest.written = self.and(rest.written, answer);
                self.sides_next(rests, *rest)
            }
            Rest::Rows { of_types } => {
                self.comparisons.rows_depth -= 1;
                if of_types {
                    self.comparisons.rows_in_work.pop();
                }
                Ok(Step::Answer(answer))
            }
            Rest::LevelsAside => {
                self.comparisons.levels_aside -= 1;
                Ok(Step::Answer(answer))
            }
            Rest::Written { left, right } => self.written_ends(left, right, answer),
            Rest::UnlessOneValue { waiting } => {
                Ok(Step::Answer(self.unless_one_value(answer, waiting)?))
            }
            Rest::Unopened { left, right, mode } => self.unopened_ends(left, right, mode, answer),
            Rest::Opened { left, right } => match answer {
                // At last, the two are one where their arguments are:
                // what the arguments leave blocked is solved from, as
                // their pairs make the two one.
                Conversion::Blocked(_) if self.comparisons.at_last => {
                    rests.push(Rest::AtLast { opened: answer });
                    self.written_begins(rests, left, right, Mode::Lazy)
                }
                Conversion::Equal | Conversion::Apart(_) | Conversion::Blocked(_) => {
                    Ok(Step::Answer(answer))
                }
            },
            Rest::AtLast { opened } => Ok(Step::Answer(match answer {
                Conversion::Apart(_) => opened,
                written @ (Conversion::Equal | Conversion::Blocked(_)) => written,
            })),
            Rest::Spine(rest) => match rest.at {
                SpineAt::Value => {
                    self.spine_level(rests, rest.left, rest.right, rest.mode, answer, true)
                }
                SpineAt::Heads => {
                    let shaped = !answer.differs();
                    self.spine_level(rests, rest.left, rest.right, rest.mode, answer, shaped)
                }
                SpineAt::Below(Some(shaped)) => {
                    self.spine_level(rests, rest.left, rest.right, rest.mode, answer, shaped)
                }
                SpineAt::Below(None) => Err(Wrong::malformed()),
                SpineAt::Last { before, shaped } => {
                    let answer = self.and(before, answer);
                    Ok(Self::spine_answers(rests, answer, shaped))
                }
            },
            Rest::Reads(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                self.reads_next(rests, rest)
            }
            Rest::Arms(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return self.matches_end(rest.answer);
                }
                self.arms_next(rests, rest)
            }
            Rest::Casts(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                self.casts_next(rests, rest)
            }
            Rest::Eta(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    // A proof that waits, as a `match` does, against one
                    // that is written.
                    return Ok(Step::Answer(
                        self.unless_one_value(rest.answer, rest.waiting)?,
                    ));
                }
                self.eta_next(rests, rest)
            }
        }
    }

    /// Compares the first `count` arguments of two runs, but those at
    /// the positions `skipped` says are declared of a proposition: a
    /// proof given there is never computed. `then` says what comes of
    /// their answer.
    #[expect(
        clippy::too_many_arguments,
        reason = "the two runs, how they are compared and what comes after"
    )]
    fn arguments_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Arguments,
        right: Arguments,
        count: u32,
        mode: Mode,
        skipped: Option<u32>,
        then: ArgumentsThen,
    ) -> Answer<Step<A>> {
        let mut rest = ArgumentsRest {
            left,
            right,
            cursor: Cursor::new(count),
            mode,
            skipped,
            answer: Conversion::Equal,
            then,
        };
        if left.count() != right.count() {
            rest.answer = self.different();
            return self.arguments_end(rest);
        }
        self.arguments_next(rests, rest)
    }

    fn arguments_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: ArgumentsRest<A>,
    ) -> Answer<Step<A>> {
        while let Some(position) = rest.cursor.next() {
            let [left, right] = self.argument_pair(rest.left, rest.right, position)?;
            if self.skips(rest.skipped, position, [left, right]) {
                continue;
            }
            let mode = rest.mode;
            rests.push(Rest::Arguments(rest));
            return Ok(Step::Ask {
                left,
                right,
                mode,
                fit: false,
            });
        }
        self.arguments_end(rest)
    }

    fn arguments_end<A: Difference>(&mut self, rest: ArgumentsRest<A>) -> Answer<Step<A>> {
        let mut answer = rest.answer;
        match rest.then {
            ArgumentsThen::Answer => Ok(Step::Answer(answer)),
            ArgumentsThen::Last(last) => {
                if answer.ends() {
                    return Ok(Step::Answer(answer));
                }
                let [left, right] = self.argument_pair(rest.left, rest.right, last)?;
                if self.skips(rest.skipped, last, [left, right]) {
                    return Ok(Step::Answer(answer));
                }
                Ok(Step::Pair {
                    before: answer,
                    left,
                    right,
                    mode: rest.mode,
                    keeps: false,
                })
            }
            ArgumentsThen::Mentions {
                left,
                right,
                fit,
                trial,
            } => {
                // The two mentions are one beside their arguments: where
                // those are blocked, the answer is once they are solved.
                if !answer.differs() && !self.rigids_one(left, right, fit)? {
                    answer = self.different();
                }
                if answer.differs() {
                    self.give_up(trial);
                }
                Ok(Step::Answer(answer))
            }
        }
    }

    /// Compares the arguments of two calls of one rigid member; the last
    /// pair is the next pair of the turn.
    fn compare_calls<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Arguments,
        right: Arguments,
        mode: Mode,
        skipped: Option<u32>,
    ) -> Answer<Step<A>> {
        let Some(last) = left.count().checked_sub(1) else {
            return Ok(Step::Answer(self.equal_if(right.count() == 0)));
        };
        self.arguments_begin(
            rests,
            left,
            right,
            last,
            mode,
            skipped,
            ArgumentsThen::Last(last),
        )
    }

    /// Two function types, or two tuple types: the same kind and count,
    /// each binder's mark and type under the same variables, then the
    /// results where they have one.
    fn binders_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Closure,
        right: Closure,
        mode: Mode,
        fit: bool,
    ) -> Answer<Step<A>> {
        let (left, right) = (self.state().region()[left], self.state().region()[right]);
        let (left_kind, count, left_result) = self.state().shape(self.work(), left)?;
        let (right_kind, right_count, right_result) = self.state().shape(self.work(), right)?;
        if count != right_count {
            return Ok(Step::Answer(self.different()));
        }
        // Two kinds that are stated, or that one unknown stands for,
        // are compared as they stand. Otherwise the parts are compared
        // first: a kind that waits may wait on what they solve.
        let kinds_after = match (left_kind, right_kind) {
            (Kinded::Is(left), Kinded::Is(right)) if left != right => {
                return Ok(Step::Answer(self.different()));
            }
            (left, right) => left != right,
        };
        let frames = [
            self.state_mut().values().frame(left.environment(), count),
            self.state_mut().values().frame(right.environment(), count),
        ];
        let rest = BindersRest {
            left,
            right,
            count,
            position: 0,
            frames,
            results: [left_result, right_result],
            type_: Value::sort(None),
            mode,
            fit,
            kinds_after,
            answer: Conversion::Equal,
        };
        self.binders_next(rests, rest)
    }

    /// The environment of a binder or of the result of one of two
    /// function types or tuple types: `visible` values of its frame.
    fn binders_inside<A>(&self, rest: &BindersRest<A>, side: usize, visible: usize) -> Environment {
        // Of two frames that are one, the left one's environment.
        let side = if rest.frames[side] == rest.frames[0] {
            0
        } else {
            side
        };
        let outside = [rest.left.environment(), rest.right.environment()][side];
        Environment::of(outside, rest.frames[side], visible as u32)
    }

    fn binders_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: BindersRest<A>,
    ) -> Answer<Step<A>> {
        if rest.position < rest.count {
            let mut types = [Value::sort(None); 2];
            for (side, closure) in [rest.left, rest.right].into_iter().enumerate() {
                let binder = self.state().binder(self.work(), closure, rest.position)?;
                let inside = self.binders_inside(&rest, side, rest.position);
                types[side] = self.evaluating(|machine, work| {
                    machine.evaluate(work, closure.instance(), binder.type_, inside)
                })?;
            }
            rest.type_ = types[0];
            let mode = rest.mode;
            rests.push(Rest::Binders(rest));
            return Ok(Step::Ask {
                left: types[0],
                right: types[1],
                mode,
                fit: false,
            });
        }
        let [left_result, right_result] = match rest.results {
            [Some(left_result), Some(right_result)] => [left_result, right_result],
            [None, None] => return self.binders_end(rest),
            _ => {
                rest.answer = self.different();
                return self.binders_end(rest);
            }
        };
        let mut results = [Value::sort(None); 2];
        for (side, (closure, result)) in [(rest.left, left_result), (rest.right, right_result)]
            .into_iter()
            .enumerate()
        {
            let inside = self.binders_inside(&rest, side, rest.count);
            results[side] = self.evaluating(|machine, work| {
                machine.evaluate(work, closure.instance(), result, inside)
            })?;
        }
        let (mode, fit) = (rest.mode, rest.fit);
        rests.push(Rest::Binders(rest));
        Ok(Step::Ask {
            left: results[0],
            right: results[1],
            mode,
            fit,
        })
    }

    /// The kinds of two function types, once their parts are compared.
    fn binders_end<A: Difference>(&mut self, rest: BindersRest<A>) -> Answer<Step<A>> {
        if !rest.kinds_after || rest.answer.ends() {
            return Ok(Step::Answer(rest.answer));
        }
        let (left, right) = (self.kind_read(rest.left), self.kind_read(rest.right));
        let next = self.kinds_one(left, right)?;
        Ok(Step::Answer(self.and(rest.answer, next)))
    }

    /// Two functions of one type are one where their bodies are, under the
    /// same variables.
    fn compare_functions<A: Difference>(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let (left, right) = (self.state().region()[left], self.state().region()[right]);
        let (_, count, Some(left_body)) = self.state().shape(self.work(), left)? else {
            return Err(Wrong::malformed());
        };
        let (_, right_count, Some(right_body)) = self.state().shape(self.work(), right)? else {
            return Err(Wrong::malformed());
        };
        if count != right_count {
            return Ok(Step::Answer(self.different()));
        }
        let left_frame = self.state_mut().values().frame(left.environment(), count);
        let right_frame = self.state_mut().values().frame(right.environment(), count);
        for position in 0..count {
            let binder = self.state().binder(self.work(), left, position)?;
            let type_ = self.evaluating(|machine, work| {
                machine.evaluate(
                    work,
                    left.instance(),
                    binder.type_,
                    Environment::of(left.environment(), left_frame, position as u32),
                )
            })?;
            let local = self.state_mut().values().local(type_);
            for frame in [left_frame, right_frame] {
                self.state_mut()
                    .values()
                    .give_in_frame(frame, position as u32, local);
            }
        }
        let left_body = self.evaluating(|machine, work| {
            machine.evaluate(
                work,
                left.instance(),
                left_body,
                Environment::of(left.environment(), left_frame, count as u32),
            )
        })?;
        let right_body = self.evaluating(|machine, work| {
            machine.evaluate(
                work,
                right.instance(),
                right_body,
                Environment::of(right.environment(), right_frame, count as u32),
            )
        })?;
        Ok(Step::Ask {
            left: left_body,
            right: right_body,
            mode,
            fit: false,
        })
    }

    /// Two telescopes, binder by binder with their marks under the same
    /// variables, and their kinds and results where `results` says.
    fn telescopes_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: crate::types::telescope::Telescope,
        right: crate::types::telescope::Telescope,
        results: bool,
        mode: Mode,
    ) -> Answer<Step<A>> {
        if left.count() - left.given() != right.count() - right.given() {
            return Ok(Step::Answer(self.different()));
        }
        let mut answer = Conversion::Equal;
        if results {
            let (one, other) = (self.telescope_kind(&left), self.telescope_kind(&right));
            answer = self.kinds_one(one, other)?;
            if answer.ends() {
                return Ok(Step::Answer(answer));
            }
        }
        let rest = TelescopesRest {
            left,
            right,
            results,
            parameter: None,
            mode,
            answer,
        };
        self.telescopes_next(rests, rest)
    }

    fn telescopes_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: TelescopesRest<A>,
    ) -> Answer<Step<A>> {
        let (one, other) = if rest.left.given() < rest.left.count() {
            let pair = (self.parameter(&rest.left)?, self.parameter(&rest.right)?);
            rest.parameter = Some(pair.0);
            pair
        } else if rest.results {
            // The results: what answers them is the answer.
            rest.parameter = None;
            (self.result(&rest.left)?, self.result(&rest.right)?)
        } else {
            return Ok(Step::Answer(rest.answer));
        };
        let mode = rest.mode;
        rests.push(Rest::Telescopes(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    /// Two values of which one at least is an `Equal`: by what each
    /// stands for, its row (`equality.rs`). None where neither is an
    /// `Equal`.
    ///
    /// The outermost pair is compared by its sides first, where two calls
    /// of one definition are one as written. Inside rows, two sides that
    /// convert give rows that convert, so where both rows open the rows
    /// alone answer, and the sides are compared directly only where a row
    /// does not open (a side that waits, an unknown). The rows of two
    /// equalities whose sides differ deep down are then read once down to
    /// where they differ, O(the nodes read), where comparing the sides
    /// first at each level of the rows read them again at each.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare_equalities<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let equality = |check: &Self, value: Value| match value
            .as_it_stands()
            .member_applied(check.state().region())
        {
            Some(rigid) => check.equality_of(rigid),
            None => None,
        };
        let (one, other) = (equality(self, left), equality(self, right));
        if one.is_none() && other.is_none() {
            return Ok(None);
        }
        if let (Some(one), Some(other)) = (one, other)
            && self.comparisons.rows_depth == 0
        {
            let then = SidesThen::Outer { left, right };
            return self.sides_begin(rests, one, other, mode, then).map(Some);
        }
        self.equalities_by_rows(rests, left, right, mode, one, other)
            .map(Some)
    }

    /// The sides of two equalities, compared as written first: what was
    /// tried is given up where they do not show the two one.
    // tidy(bounded): two levels: the sides of two equalities are compared first where no row is in
    // work, and again from the rows only where one is, so the sides begin again from the rows once
    fn sides_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        one: crate::types::equality::Equality,
        other: crate::types::equality::Equality,
        mode: Mode,
        then: SidesThen,
    ) -> Answer<Step<A>> {
        let trial = self.trial();
        let same = self
            .state()
            .same_global(one.former.global(), other.former.global());
        let written = self.equal_if(same);
        let rest = SidesRest {
            one,
            other,
            cursor: Cursor::new(3),
            same,
            trial,
            mode,
            written,
            then,
        };
        self.sides_next(rests, rest)
    }

    // tidy(bounded): two levels: the sides of two equalities are compared first where no row is in
    // work, and again from the rows only where one is, so the sides begin again from the rows once
    fn sides_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: SidesRest<A>,
    ) -> Answer<Step<A>> {
        if !rest.written.ends()
            && let Some(at) = rest.cursor.next()
        {
            let (one, other) = (rest.one, rest.other);
            let [left, right] = [
                [one.of, other.of],
                [one.left, other.left],
                [one.right, other.right],
            ][at as usize];
            let mode = rest.mode;
            rests.push(Rest::Sides(Box::new(rest)));
            return Ok(Step::Ask {
                left,
                right,
                mode,
                fit: false,
            });
        }
        // The sides of two formers that differ stand at no one place.
        let written = Self::nothing_beside(rest.written, rest.same);
        // As written, what does not show the two one is given up.
        if written.differs() || (rest.mode == Mode::AsWritten && !written.is_equal()) {
            self.give_up(rest.trial);
        }
        if !written.differs() {
            return Ok(Step::Answer(written));
        }
        match rest.then {
            SidesThen::Outer { left, right } => self.equalities_by_rows(
                rests,
                left,
                right,
                rest.mode,
                Some(rest.one),
                Some(rest.other),
            ),
            SidesThen::Inner {
                left,
                right,
                one,
                other,
                rows,
            } => self.equalities_rows(rests, left, right, rest.mode, Some(one), Some(other), rows),
        }
    }

    /// Two equalities by their rows, past their sides as written where
    /// the pair is the outermost.
    // tidy(bounded): two levels: the sides of two equalities are compared first where no row is in
    // work, and again from the rows only where one is, so the sides begin again from the rows once
    fn equalities_by_rows<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        one: Option<crate::types::equality::Equality>,
        other: Option<crate::types::equality::Equality>,
    ) -> Answer<Step<A>> {
        let row = |check: &mut Self, equality, value| match equality {
            Some(equality) => check.row(equality),
            None => Ok(Some(crate::types::equality::Row::Type(value))),
        };
        let rows = (row(self, one, left)?, row(self, other, right)?);
        if let (Some(one), Some(other)) = (one, other)
            && self.comparisons.rows_depth > 0
            && !matches!(rows, (Some(_), Some(_)))
        {
            let then = SidesThen::Inner {
                left,
                right,
                one,
                other,
                rows,
            };
            return self.sides_begin(rests, one, other, mode, then);
        }
        self.equalities_rows(rests, left, right, mode, one, other, rows)
    }

    /// What two equalities stand for, found.
    #[expect(
        clippy::too_many_arguments,
        reason = "the two values, their equalities and their rows"
    )]
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn equalities_rows<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        one: Option<crate::types::equality::Equality>,
        other: Option<crate::types::equality::Equality>,
        rows: (
            Option<crate::types::equality::Row>,
            Option<crate::types::equality::Row>,
        ),
    ) -> Answer<Step<A>> {
        let both = one.is_some() && other.is_some();
        // Of two equalities, one that stands for nothing else is compared
        // as it is with what the other stands for:
        // `Equal(natural(a), natural(b))` beside the `Equal(a, b)` of two
        // integers of a fixed type.
        let (one_row, other_row) = match rows {
            (Some(one), Some(other)) => (one, other),
            (Some(one), None) if both => (one, crate::types::equality::Row::Type(right)),
            (None, Some(other)) if both => (crate::types::equality::Row::Type(left), other),
            _ => return Ok(Step::Answer(self.different())),
        };
        // The row of the equality of two applications of a `type` that
        // holds itself holds that equality again. The rows are
        // unfoldings, so two equalities are one where no depth of their
        // rows tells them apart: a pair met inside its own rows is one.
        // This is how two recursive types are compared (recalled, not
        // read: Amadio and Cardelli, "Subtyping recursive types", TOPLAS
        // 1993). Only an equality of types holds itself so: the rows of
        // an equality of values go down the fields of the sides, which
        // end. O(the pairs of types in work) comparisons as written, each
        // a run of its own, which compares nothing but as written.
        let of_types = match one.or(other) {
            Some(equality) => self
                .weak_head(equality.of)?
                .as_it_stands()
                .sort_parts()
                .is_some(),
            None => false,
        };
        if of_types {
            for at in 0..self.comparisons.rows_in_work.len() {
                let [earlier_left, earlier_right] = self.comparisons.rows_in_work[at];
                let trial = self.trial();
                let one: Conversion = self.compare(left, earlier_left, Mode::AsWritten)?;
                let mut same = one.is_equal();
                if same {
                    let other: Conversion = self.compare(right, earlier_right, Mode::AsWritten)?;
                    same = other.is_equal();
                }
                if same {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.passed_over(trial);
            }
            self.comparisons.rows_in_work.push([left, right]);
        }
        self.comparisons.rows_depth += 1;
        rests.push(Rest::Rows { of_types });
        self.rows_one(rests, one_row, other_row, mode)
    }

    /// Whether what two equalities stand for is one.
    fn rows_one<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: crate::types::equality::Row,
        right: crate::types::equality::Row,
        mode: Mode,
    ) -> Answer<Step<A>> {
        use crate::types::equality::Row;
        let (left, right) = match (left, right) {
            // A type a row gives is mentioned at no level of its own: an
            // equality is at every level.
            (Row::Type(one), Row::Type(other)) => {
                self.comparisons.levels_aside += 1;
                rests.push(Rest::LevelsAside);
                return Ok(Step::Ask {
                    left: one,
                    right: other,
                    mode,
                    fit: false,
                });
            }
            (Row::Type(type_), row) | (row, Row::Type(type_)) => {
                match self.row_of_binders(type_)? {
                    Some(binders) => (row, binders),
                    None => return Ok(Step::Answer(self.different())),
                }
            }
            pair => pair,
        };
        match (left, right) {
            (Row::Pointwise(one), Row::Pointwise(other)) => {
                self.telescopes_begin(rests, one, other, true, mode)
            }
            (Row::Fields(one, _), Row::Fields(other, _)) => {
                self.telescopes_begin(rests, one, other, false, mode)
            }
            _ => Ok(Step::Answer(self.different())),
        }
    }

    /// Two values that wait on one head, compared as written: what
    /// eliminates them is one, and where the head is a definition the two
    /// mentions of it are one, their levels equal by variance, binder
    /// levels aside where both are calls.
    fn written_begins<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        rests.push(Rest::Written { left, right });
        match (left, right) {
            (Value::Neutral(left), Value::Neutral(right)) => {
                self.spines_begin(rests, left, right, mode)
            }
            _ => Ok(Step::Answer(self.equal_if(left == right))),
        }
    }

    fn written_ends<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        written: Conversion<A>,
    ) -> Answer<Step<A>> {
        if written.differs() {
            return Ok(Step::Answer(written));
        }
        // The two mentions are one beside their spines: where those are
        // blocked, the answer is once they are solved.
        let (Some(left_mention), Some(right_mention)) = (
            self.head(left).and_then(Head::definition),
            self.head(right).and_then(Head::definition),
        ) else {
            return Ok(Step::Answer(written));
        };
        let kind = if self.is_call(left) && self.is_call(right) {
            OneKind::Calls
        } else {
            OneKind::Mentions
        };
        let one = self.mentions_one(left_mention, right_mention, kind)?;
        let next = self.equal_if(one);
        Ok(Step::Answer(self.and(written, next)))
    }

    /// Two values that wait on two heads, each with a case in its spine
    /// under as many eliminations: compared as two of one head are, by
    /// what the cases wait on and by their terms, then the eliminations
    /// above. Different for any other two. O(the two spines) beside the
    /// pairs it asks.
    fn cases_alike<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let (Some((_, one)), Some((_, other))) =
            (self.outermost_case(left), self.outermost_case(right))
        else {
            return Ok(Step::Answer(self.different()));
        };
        match (
            left.as_it_stands().neutral(),
            right.as_it_stands().neutral(),
        ) {
            (Some(left), Some(right)) if one == other => {
                self.spines_begin(rests, left, right, mode)
            }
            _ => Ok(Step::Answer(self.different())),
        }
    }

    /// Two values that wait, compared as written by their spines where
    /// they are of one head, else as two cases alike.
    fn written_or_alike<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        same: bool,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        if same {
            self.written_begins(rests, left, right, mode)
        } else {
            self.cases_alike(rests, left, right, mode)
        }
    }

    /// Two values that wait, a local or a neutral each.
    // tidy(decides opened_value): a side of a comparison opened: conversion's own step
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare_waiting<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Step<A>> {
        let (Some(left_head), Some(right_head)) = (self.head(left), self.head(right)) else {
            return Err(Wrong::malformed());
        };
        let same = match (left_head, right_head) {
            (Head::Local(left), Head::Local(right)) => left == right,
            (Head::Definition(left), Head::Definition(right)) => {
                self.state().same_global(left.global(), right.global())
            }
            // Two casts are compared by their parts, and two proofs the
            // checker wrote are one.
            (Head::Cast(_), Head::Cast(_))
            | (Head::Ap(_), Head::Ap(_))
            | (Head::Decided(_), Head::Decided(_)) => true,
            // Two moves are one where they are one term in one place.
            (Head::Unopened(left), Head::Unopened(right)) => {
                let (left, right) = (self.state().region()[left], self.state().region()[right]);
                self.state().same_term(left, right) && left.environment() == right.environment()
            }
            // What two declared members give is compared with the
            // members at their arguments.
            (Head::Member(_), Head::Member(_)) => true,
            // Two join points of one statement of one term, compared by
            // what the term reads of their scopes.
            (Head::Join(left, at), Head::Join(right, there)) => {
                at == there
                    && self
                        .state()
                        .same_term(self.state().region()[left], self.state().region()[right])
            }
            _ => false,
        };
        let (left_order, right_order) = (
            self.opening_order(left_head),
            self.opening_order(right_head),
        );
        if mode == Mode::AsWritten {
            return self.written_or_alike(rests, same, left, right, mode);
        }
        // A held definition opens against a value of another head,
        // whatever its arguments, but in a `match` that waits, which
        // opens to no other head (`waiting_match`).
        if !same {
            for (one, one_head, other, left_side) in [
                (left, left_head, right, true),
                (right, right_head, left, false),
            ] {
                if let (Some(neutral), Some(held)) =
                    (one.as_it_stands().neutral(), one_head.definition())
                    && self.state().only_when_closed(self.work(), held.global())
                    && !self.waiting_match(one)?
                {
                    // Against a number the call is an atom, and the
                    // linear forms, read before, have answered.
                    if self.is_arithmetic(other) {
                        if self.held_step(neutral, false)?.is_none() {
                            return Ok(Step::Answer(self.different()));
                        }
                        break;
                    }
                    let Some(step) = self.held_step(neutral, true)? else {
                        continue;
                    };
                    let (left, right) = if left_side {
                        (step, right)
                    } else {
                        (left, step)
                    };
                    return Ok(Step::Pair {
                        before: Conversion::Equal,
                        left,
                        right,
                        mode,
                        keeps: true,
                    });
                }
            }
        }
        if left_order.is_none() && right_order.is_none() {
            // Neither head opens, but a `match` on a proof may be its
            // branch by its indices.
            let (left_opened, right_opened) = (self.opened_value(left)?, self.opened_value(right)?);
            if left_opened.is_some() || right_opened.is_some() {
                return Ok(Step::Pair {
                    before: Conversion::Equal,
                    left: left_opened.unwrap_or(left),
                    right: right_opened.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
            rests.push(Rest::UnlessOneValue { waiting: left });
            return self.written_or_alike(rests, same, left, right, mode);
        }
        if same && mode == Mode::Lazy {
            // Tried as written, in a run of its own that compares nothing
            // but as written: what it kept goes where it does not show
            // the two to be one.
            let trial = self.trial();
            let written: Conversion =
                self.run(|check, rests| check.written_begins(rests, left, right, Mode::AsWritten))?;
            if written.is_equal() {
                return Ok(Step::Answer(Conversion::Equal));
            }
            self.passed_over(trial);
        }
        // Of two different heads the one that opens first is opened, and
        // both where neither comes first; of two of one head, both. A
        // `match` that waits stays as it stands, and then the other side
        // is opened.
        let (open_left, open_right) = if same || mode == Mode::Opened {
            (true, true)
        } else {
            (left_order >= right_order, right_order >= left_order)
        };
        let mut left_side = if open_left {
            self.side_opened(left, mode)?
        } else {
            Opened::Not
        };
        let mut right_side = if open_right {
            self.side_opened(right, mode)?
        } else {
            Opened::Not
        };
        if !same && left_side.value().is_none() && right_side.value().is_none() {
            // The one chosen does not open: the other may.
            if !open_left {
                left_side = self.side_opened(left, mode)?;
            }
            if !open_right {
                right_side = self.side_opened(right, mode)?;
            }
        }
        Ok(match (left_side, right_side) {
            // Two `match`es that wait: by the values they were given and
            // their cases.
            (Opened::Waits, Opened::Waits) => {
                rests.push(Rest::UnlessOneValue { waiting: left });
                return self.cases_alike(rests, left, right, mode);
            }
            (Opened::To(left_value), Opened::To(right_value)) if same => {
                rests.push(Rest::Opened { left, right });
                Step::Ask {
                    left: left_value,
                    right: right_value,
                    mode: Mode::Opened,
                    fit,
                }
            }
            (Opened::To(left_value), _) => Step::Pair {
                before: Conversion::Equal,
                left: left_value,
                right: right_side.value().unwrap_or(right),
                mode,
                keeps: true,
            },
            (_, Opened::To(right_value)) => Step::Pair {
                before: Conversion::Equal,
                left,
                right: right_value,
                mode,
                keeps: true,
            },
            _ => {
                rests.push(Rest::Unopened { left, right, mode });
                return self.written_or_alike(rests, same, left, right, mode);
            }
        })
    }

    /// A side of two values that wait, opened (`opened_side`), but a
    /// `match` that waits, which stays as it stands: its test is the
    /// weak head that opens it otherwise.
    fn side_opened(&mut self, value: Value, mode: Mode) -> Answer<Opened> {
        if self.outermost_case(value).is_some() {
            let (head, waits) = self.compared_head(value)?;
            return Ok(if waits {
                Opened::Waits
            } else if head == value {
                Opened::Not
            } else {
                Opened::To(head)
            });
        }
        Ok(match self.opened_side(value, mode)? {
            Some(opened) => Opened::To(opened),
            None => Opened::Not,
        })
    }

    /// Two values that wait and that neither opens, once compared as
    /// written.
    fn unopened_ends<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
        written: Conversion<A>,
    ) -> Answer<Step<A>> {
        // A cast that waits between two function types is a function up
        // to eta: both are called on new variables, where the cast
        // computes.
        if written.differs() {
            let between = match self.cast_to_function(left)? {
                Some(to) => Some(to),
                None => self.cast_to_function(right)?,
            };
            if let Some(to) = between {
                let mut telescope = self.telescope_of(to)?;
                let count = telescope.count();
                let given = self.state_mut().values().reserve(count as usize);
                for position in 0..count {
                    let variable = self.bind(&mut telescope)?;
                    self.state_mut().values().give(given, position, variable);
                }
                return Ok(Step::Pair {
                    before: Conversion::Equal,
                    left: self.evaluating(|machine, work| machine.applied(work, left, given))?,
                    right: self.evaluating(|machine, work| machine.applied(work, right, given))?,
                    mode,
                    keeps: false,
                });
            }
        }
        Ok(Step::Answer(self.unless_one_value(written, left)?))
    }

    /// A value that waits against one that does not: the first is opened
    /// where it opens, and eta answers where it does not. `right` says
    /// the value that waits is the right one of the pair asked.
    fn compare_with_waiting<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        waiting: Value,
        other: Value,
        mode: Mode,
        right: bool,
    ) -> Answer<Step<A>> {
        if mode == Mode::AsWritten {
            return Ok(Step::Answer(self.different()));
        }
        match self.compare_with_waiting_by_eta(rests, waiting, other, mode, right)? {
            // A proof that waits, as a `match` does, against one that is
            // written.
            Step::Answer(written @ Conversion::Apart(_)) => {
                Ok(Step::Answer(self.unless_one_value(written, waiting)?))
            }
            step @ (Step::Answer(_) | Step::Pair { .. } | Step::Ask { .. }) => Ok(step),
        }
    }

    fn compare_with_waiting_by_eta<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        waiting: Value,
        other: Value,
        mode: Mode,
        right: bool,
    ) -> Answer<Step<A>> {
        // Nothing is tried as written against a value that does not
        // wait, so the one that waits is opened to its weak head at
        // once: a step at a time would run each level of its spine
        // again at every step of the head (`evaluate.rs`,
        // `towards_weak_head`).
        let mut opened = self.weak_head(waiting)?;
        // A held definition opens against a value that does not wait,
        // whatever its arguments, but a number, where it is an atom.
        if opened == waiting
            && let Some(neutral) = waiting.as_it_stands().neutral()
            && !self.is_arithmetic(other)
            && let Some(step) = self.held_step(neutral, true)?
        {
            opened = step;
        }
        if opened != waiting {
            let (left, right) = if right {
                (other, opened)
            } else {
                (opened, other)
            };
            return Ok(Step::Pair {
                before: Conversion::Equal,
                left,
                right,
                mode,
                keeps: true,
            });
        }
        let fields = match other {
            Value::Function(function) => {
                return self.compare_with_function(waiting, function, mode);
            }
            Value::Tuple(tuple) => {
                let fields = self.state().region()[tuple].fields();
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Step::Answer(self.different()));
                };
                if record.constructor.is_some() || record.fields() != fields.count() {
                    return Ok(Step::Answer(self.different()));
                }
                fields
            }
            Value::Rigid(rigid) => {
                let rigid = self.state().region()[rigid];
                // An equality against a type that waits: what it stands
                // for, where that is a type of its own.
                if let Some(equality) = self.equality_of(rigid) {
                    return Ok(match self.row(equality)? {
                        Some(crate::types::equality::Row::Type(type_)) => {
                            let (left, right) = if right {
                                (type_, waiting)
                            } else {
                                (waiting, type_)
                            };
                            Step::Pair {
                                before: Conversion::Equal,
                                left,
                                right,
                                mode,
                                keeps: false,
                            }
                        }
                        _ => Step::Answer(self.different()),
                    });
                }
                // A member applied that is no constructor is no record.
                return Ok(Step::Answer(self.different()));
            }
            Value::Constructed(constructed) => {
                let node = self.state().region()[constructed];
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Step::Answer(self.different()));
                };
                let same = record.constructor.is_some_and(|constructor| {
                    self.state()
                        .same_global(constructor.global(), node.global())
                });
                if !same || node.fields().count() != record.fields() {
                    return Ok(Step::Answer(self.different()));
                }
                node.fields()
            }
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::TupleType(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return Ok(Step::Answer(self.different())),
        };
        // Each field against that field of the value that waits; the last
        // pair is the next pair of the turn.
        let count = fields.count();
        let Some(before_last) = count.checked_sub(1) else {
            return Ok(Step::Answer(Conversion::Equal));
        };
        let rest = EtaRest {
            fields,
            cursor: Cursor::new(before_last),
            waiting,
            mode,
            answer: Conversion::Equal,
        };
        self.eta_next(rests, rest)
    }

    fn eta_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: EtaRest<A>,
    ) -> Answer<Step<A>> {
        let field_pair = |check: &mut Self, rest: &EtaRest<A>, field: u32| -> Answer<[Value; 2]> {
            let written = check
                .state()
                .region()
                .argument(rest.fields, field)
                .ok_or(Wrong::malformed())?;
            let projected =
                check.evaluating(|machine, work| machine.project(work, rest.waiting, field))?;
            Ok([written, projected])
        };
        if let Some(field) = rest.cursor.next() {
            let [left, right] = field_pair(self, &rest, field)?;
            let mode = rest.mode;
            rests.push(Rest::Eta(rest));
            return Ok(Step::Ask {
                left,
                right,
                mode,
                fit: false,
            });
        }
        let [left, right] = field_pair(self, &rest, rest.cursor.count)?;
        Ok(Step::Pair {
            before: rest.answer,
            left,
            right,
            mode: rest.mode,
            keeps: false,
        })
    }

    /// Eta of functions: a function and a value that waits are one where
    /// the body and the value at the same new variables are.
    fn compare_with_function<A: Difference>(
        &mut self,
        waiting: Value,
        function: Closure,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let mut telescope = self.telescope_of(function)?;
        let count = telescope.count();
        let given = self.state_mut().values().reserve(count as usize);
        for position in 0..count {
            let variable = self.bind(&mut telescope)?;
            self.state_mut().values().give(given, position, variable);
        }
        let body = self.result(&telescope)?;
        let applied = self.evaluating(|machine, work| machine.applied(work, waiting, given))?;
        Ok(Step::Pair {
            before: Conversion::Equal,
            left: body,
            right: applied,
            mode,
            keeps: false,
        })
    }

    /// What eliminates two neutrals of one head, from the head outward,
    /// each level a rest that waits for the levels below it. A
    /// comparison that goes on past a pair apart goes on along a spine
    /// only where what is before is of one shape: of one head, with as
    /// many eliminations, each of one kind, a field or an address of one
    /// field, a call on as many arguments. Two spines of two shapes hold
    /// no pair beside their difference: their parts stand at no one
    /// place.
    fn spines_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut left: Neutral,
        mut right: Neutral,
        mode: Mode,
    ) -> Answer<Step<A>> {
        loop {
            if left == right {
                return Ok(Self::spine_answers(rests, Conversion::Equal, true));
            }
            let (left_node, right_node) =
                (self.state().region()[left], self.state().region()[right]);
            let rest = |at| {
                Rest::Spine(SpineRest {
                    left: left_node,
                    right: right_node,
                    mode,
                    at,
                })
            };
            // What two cases wait on is compared as two values, so two
            // proofs are one whatever their heads; any other elimination is
            // of one head, compared from the head outward.
            if left_node
                .elimination()
                .and_then(Elimination::case)
                .is_some()
                && right_node
                    .elimination()
                    .and_then(Elimination::case)
                    .is_some()
            {
                let (one, other) = (
                    left_node.eliminated().ok_or(Wrong::malformed())?,
                    right_node.eliminated().ok_or(Wrong::malformed())?,
                );
                rests.push(rest(SpineAt::Value));
                return Ok(Step::Ask {
                    left: one,
                    right: other,
                    mode,
                    fit: false,
                });
            }
            match (left_node.of(), right_node.of()) {
                // Two heads: one variable or one definition, as whoever
                // asks has seen, or two casts, compared by their parts.
                (None, None) => {
                    return match (left_node.head(), right_node.head()) {
                        (Head::Member(one), Head::Member(other)) if one != other => {
                            rests.push(rest(SpineAt::Heads));
                            Ok(Step::Ask {
                                left: Value::Rigid(one),
                                right: Value::Rigid(other),
                                mode,
                                fit: false,
                            })
                        }
                        (Head::Join(one, at), Head::Join(other, there)) if one != other => {
                            let node = self.state().region()[one];
                            if at != there
                                || !self.state().same_term(node, self.state().region()[other])
                            {
                                let heads = self.different();
                                self.spine_level(rests, left_node, right_node, mode, heads, false)
                            } else {
                                let before = self.state().names_before(self.work(), node, at)?;
                                rests.push(rest(SpineAt::Heads));
                                let (left, right) =
                                    (self.state().region()[one], self.state().region()[other]);
                                self.reads_begin(rests, (left, right), before, None, mode)
                            }
                        }
                        (Head::Unknown(one), Head::Unknown(other))
                            if one != other && !self.one_reading(one, other) =>
                        {
                            let heads = self.different();
                            self.spine_level(rests, left_node, right_node, mode, heads, false)
                        }
                        (Head::Cast(one), Head::Cast(other)) if one != other => {
                            rests.push(rest(SpineAt::Heads));
                            let casts = CastsRest {
                                pairs: self.cast_parts(one, other),
                                cursor: Cursor::new(3),
                                mode,
                                answer: Conversion::Equal,
                            };
                            self.casts_next(rests, casts)
                        }
                        _ => self.spine_level(
                            rests,
                            left_node,
                            right_node,
                            mode,
                            Conversion::Equal,
                            true,
                        ),
                    };
                }
                (Some(left_of), Some(right_of)) => {
                    // A level walked is a step, as a turn is: no walk of a
                    // spine repeated at each level escapes the bound.
                    self.state_mut().step()?;
                    rests.push(rest(SpineAt::Below(None)));
                    self.holds(rests)?;
                    (left, right) = (left_of, right_of);
                }
                _ => {
                    let different = self.different();
                    return self.spine_level(rests, left_node, right_node, mode, different, false);
                }
            }
        }
    }

    /// A level of two spines once what is below it is compared: `before`
    /// is its answer, and `below` says it was of one shape.
    fn spine_level<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: crate::value::NeutralNode,
        right: crate::value::NeutralNode,
        mode: Mode,
        before: Conversion<A>,
        below: bool,
    ) -> Answer<Step<A>> {
        let shaped = below
            && match (left.elimination(), right.elimination()) {
                (None, None) | (Some(Elimination::Case(..)), Some(Elimination::Case(..))) => true,
                (Some(Elimination::Apply(one)), Some(Elimination::Apply(other)))
                | (
                    Some(Elimination::Address(_, Addressed::View(one))),
                    Some(Elimination::Address(_, Addressed::View(other))),
                ) => one.count() == other.count(),
                (Some(Elimination::Project(one)), Some(Elimination::Project(other))) => {
                    one == other
                }
                (
                    Some(Elimination::Address(_, Addressed::Field(one))),
                    Some(Elimination::Address(_, Addressed::Field(other))),
                ) => one == other,
                _ => false,
            };
        if before.ends() || (A::GOES_ON && !shaped && before.differs()) {
            return Ok(Self::spine_answers(rests, before, shaped));
        }
        let last = SpineAt::Last { before, shaped };
        let rest = Rest::Spine(SpineRest {
            left,
            right,
            mode,
            at: last,
        });
        let last = match (left.elimination(), right.elimination()) {
            (None, None) => Conversion::Equal,
            (Some(Elimination::Apply(given)), Some(Elimination::Apply(other))) => {
                // The arguments a definition is called on first are at
                // the binders it declares.
                let skipped = match (left.head(), left.of()) {
                    (Head::Definition(mention), Some(of))
                        if self.state().region()[of].of().is_none() =>
                    {
                        self.skipped_positions(mention.global(), given.count())?
                    }
                    _ => None,
                };
                rests.push(rest);
                return self.arguments_begin(
                    rests,
                    given,
                    other,
                    given.count(),
                    mode,
                    skipped,
                    ArgumentsThen::Answer,
                );
            }
            // The type of a view is the value's at its values: the two
            // views compare by them.
            (
                Some(Elimination::Address(_, Addressed::View(given))),
                Some(Elimination::Address(_, Addressed::View(other))),
            ) => {
                rests.push(rest);
                return self.arguments_begin(
                    rests,
                    given,
                    other,
                    given.count(),
                    mode,
                    None,
                    ArgumentsThen::Answer,
                );
            }
            (Some(Elimination::Case(closure, stopped)), Some(Elimination::Case(other, at))) => {
                let waited = left.eliminated().ok_or(Wrong::malformed())?;
                rests.push(rest);
                return self.cases_begin(rests, (closure, stopped), (other, at), waited, mode);
            }
            (Some(Elimination::Project(left)), Some(Elimination::Project(right))) => {
                self.equal_if(left == right)
            }
            // The type of the address of a field is that of the field of
            // the record at the address: the two addresses compare by it.
            (
                Some(Elimination::Address(_, Addressed::Field(left))),
                Some(Elimination::Address(_, Addressed::Field(right))),
            ) => self.equal_if(left == right),
            _ => self.different(),
        };
        let answer = self.and(before, last);
        Ok(Self::spine_answers(rests, answer, shaped))
    }

    /// The answer of a level of two spines, holding no pair beside a
    /// difference where they are not of one shape; the level above, where
    /// one waits on it, is told whether it was.
    fn spine_answers<A: Difference>(
        rests: &mut [Rest<A>],
        answer: Conversion<A>,
        shaped: bool,
    ) -> Step<A> {
        if let Some(Rest::Spine(SpineRest {
            at: SpineAt::Below(below @ None),
            ..
        })) = rests.last_mut()
        {
            *below = Some(shaped);
        }
        Step::Answer(Self::nothing_beside(answer, shaped))
    }

    /// Two cases that wait on one value. Of one term at one cursor, they
    /// are one where what the sequence reads of its scope from the case
    /// on agrees, the names bound before the case among it: the value the
    /// case takes apart is no part of that, so two cases on two proofs
    /// are one where the rest is. Of two terms, they are one where they
    /// name the same constructors, with as many fields, and have a default
    /// branch alike, and where their motives, the two taken at each named
    /// constructor over the same new fields, and their default branches
    /// are one. O(what the sequence reads, or the arms) comparisons, beside
    /// the walk of the term the first time it is asked (`reads.rs`).
    fn cases_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: (Closure, u32),
        right: (Closure, u32),
        waited: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let (one, other) = (
            self.state().region()[left.0],
            self.state().region()[right.0],
        );
        if left.1 == right.1 && self.state().same_term(one, other) {
            let before = self.state().names_before(self.work(), one, left.1)?;
            return self.reads_begin(rests, (one, other), before, Some(left.1), mode);
        }
        if !self.matches_begin(one, other) {
            return Ok(Step::Answer(self.different()));
        }
        let one_arms = self.state().case_arms(self.work(), one, left.1)?;
        let other_arms = self.state().case_arms(self.work(), other, right.1)?;
        if one_arms.named != other_arms.named
            || one_arms.default.is_some() != other_arms.default.is_some()
        {
            let different = self.different();
            return self.matches_end(different);
        }
        let Some(type_) = self.matched_type(waited)? else {
            let different = self.different();
            return self.matches_end(different);
        };
        let Some(former) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            let different = self.different();
            return self.matches_end(different);
        };
        let constructors = self
            .state()
            .constructor_mentions(self.work(), former.mention());
        let scrutinee = self.state_mut().values().local(type_);
        let mut arms = vec![(
            Compared::Branches([one_arms.motive, other_arms.motive], true),
            scrutinee.into(),
        )];
        for &(number, _) in &one_arms.named {
            let Some(&constructor) = number.item(&constructors) else {
                return Err(Wrong::malformed());
            };
            let built = self.constructed(former, constructor, Environment::EMPTY)?;
            let compared = Compared::Constructor(number, built.fields.len());
            arms.push((compared, built.value));
        }
        if let (Some(one), Some(other)) = (one_arms.default, other_arms.default) {
            arms.push((Compared::Branches([one, other], false), scrutinee.into()));
        }
        let rest = ArmsRest {
            left,
            right,
            cursor: Cursor::new(arms.len() as u32),
            arms,
            mode,
            answer: Conversion::Equal,
        };
        self.arms_next(rests, rest)
    }

    /// Two closures of one term are one where they agree on what the
    /// term reads of their environments, a variable read only through
    /// fields at those fields, and on the `inner` values that stand in
    /// front of that. With `from`, the term is a sequence stopped at the
    /// case at that cursor, read from there on (`reads.rs`).
    ///
    /// Time: O(what the term reads), beside the walk of the term the
    /// first time it is asked (`reads.rs`).
    fn reads_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        (left, right): (crate::value::ClosureNode, crate::value::ClosureNode),
        inner: u32,
        from: Option<u32>,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let reads = self.evaluating(|machine, work| machine.term_reads(work, left, inner, from))?;
        let rest = ReadsRest {
            left,
            right,
            reads,
            cursor: Cursor::new(reads.count()),
            mode,
            answer: Conversion::Equal,
        };
        self.reads_next(rests, rest)
    }

    fn reads_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: ReadsRest<A>,
    ) -> Answer<Step<A>> {
        let Some(at) = rest.cursor.next() else {
            return Ok(Step::Answer(rest.answer));
        };
        let (mut one, field) = self
            .state()
            .read_at(rest.reads, rest.left.environment(), at)?;
        let (mut other, _) = self
            .state()
            .read_at(rest.reads, rest.right.environment(), at)?;
        if field != crate::reads::WHOLE && one != other {
            one = self.evaluating(|machine, work| machine.project(work, one, field))?;
            other = self.evaluating(|machine, work| machine.project(work, other, field))?;
        }
        let mode = rest.mode;
        rests.push(Rest::Reads(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    /// Two cases of two terms are compared by their arms: whether they
    /// may be, and their two terms in work from here on. A pair of the same two terms met again inside its
    /// own branches is not one: on data, a branch that calls its
    /// function opens two more there at each level, and the comparison
    /// would never end. So two functions of one shape that call
    /// themselves are not one at a variable, which only induction shows.
    /// O(the pairs in work).
    fn matches_begin(
        &mut self,
        left: crate::value::ClosureNode,
        right: crate::value::ClosureNode,
    ) -> bool {
        let pair = [
            (left.instance(), left.term()),
            (right.instance(), right.term()),
        ];
        if self.comparisons.matches_in_work.contains(&pair) {
            return false;
        }
        self.comparisons.matches_in_work.push(pair);
        true
    }

    /// The answer of the arms of two cases, their terms out of work.
    fn matches_end<A>(&mut self, answer: Conversion<A>) -> Answer<Step<A>> {
        self.comparisons.matches_in_work.pop();
        Ok(Step::Answer(answer))
    }

    fn arms_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: ArmsRest<A>,
    ) -> Answer<Step<A>> {
        let Some(at) = rest.cursor.next() else {
            return self.matches_end(rest.answer);
        };
        let (arm, value) = rest.arms[at as usize];
        let taken = |check: &mut Self, (stopped, cursor): (Closure, u32), side: usize| {
            let closure = check.state().region()[stopped];
            check.evaluating(|machine, work| match arm {
                // The case taken at the value of the constructor: its
                // branch, or the rest of its sequence.
                Compared::Constructor(number, fields) => {
                    machine.case_taken(work, (stopped, cursor), (number, fields), value)
                }
                Compared::Branches(branches, true) => {
                    machine.enter_branch(work, closure, branches[side], &[value])
                }
                Compared::Branches(branches, false) => {
                    machine.enter_branch(work, closure, branches[side], &[])
                }
            })
        };
        let one = taken(self, rest.left, 0)?;
        let other = taken(self, rest.right, 1)?;
        let mode = rest.mode;
        rests.push(Rest::Arms(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    fn casts_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: CastsRest<A>,
    ) -> Answer<Step<A>> {
        let Some(at) = rest.cursor.next() else {
            return Ok(Step::Answer(rest.answer));
        };
        let (one, other) = rest.pairs[at as usize];
        let mode = rest.mode;
        rests.push(Rest::Casts(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    /// Whether two readings of unknowns are one value whatever the
    /// unknown is solved to: one unknown, read in two environments that
    /// hold the same values for its scope, since its solution is a term
    /// of that scope. O(the binders from the innermost to the last that
    /// differs).
    fn one_reading(&self, left: crate::value::Flexible, right: crate::value::Flexible) -> bool {
        let (unknown, home) = self.flexible_shape(left);
        let (other, read) = self.flexible_shape(right);
        unknown == other
            && self
                .differing(home, read, self.work().unknown_depth(unknown))
                .is_some_and(|differ| differ.is_empty())
    }

    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare_heads<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Step<A>> {
        let (left_unknown, right_unknown) =
            (self.state().flexible(left), self.state().flexible(right));
        let headed = match (left_unknown, right_unknown) {
            (Some(unknown), _) => Some((unknown, Side::Left)),
            (None, Some(unknown)) => Some((unknown, Side::Right)),
            (None, None) => None,
        };
        if let Some((unknown, side)) = headed {
            if mode == Mode::AsWritten {
                return Ok(Step::Answer(self.different()));
            }
            // One unknown applied to values that convert is one value
            // whatever it is solved to, as Agda and Lean answer a
            // metavariable against itself at spines that convert: the
            // spines compared, in a run of its own, and passed over where
            // it does not show them one, since the unknown may drop what
            // differs.
            if left_unknown == right_unknown {
                if let (Some(left), Some(right)) = (
                    left.as_it_stands().unknown(),
                    right.as_it_stands().unknown(),
                ) && self.one_reading(left, right)
                {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                let trial = self.trial();
                let written: Conversion =
                    self.run(|check, rests| check.written_begins(rests, left, right, mode))?;
                if written.is_equal() {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.passed_over(trial);
            }
            // A reading stuck on the unknown, as a `match` of it, against
            // a value of no unknown that opens to a reading stuck on the
            // same one: the two are compared opened, as Agda compares two
            // terms blocked once both are reduced (`Conversion.hs`,
            // `compareAtom`, `reduceB`). Else the other side stays as it
            // was found, which whoever solves the pair solves it with.
            if left_unknown.is_none() || right_unknown.is_none() {
                let (stuck, other) = match side {
                    Side::Left => (left, right),
                    Side::Right => (right, left),
                };
                if stuck.as_it_stands().unknown().is_none() {
                    let met = self.state().region().met_mark();
                    let opened = self.weak_head(other)?;
                    if opened != other && self.state().flexible(opened) == Some(unknown) {
                        let (left, right) = match side {
                            Side::Left => (left, opened),
                            Side::Right => (opened, right),
                        };
                        return Ok(Step::Pair {
                            before: Conversion::Equal,
                            left,
                            right,
                            mode,
                            keeps: true,
                        });
                    }
                    self.state_mut().values().unmet(met);
                }
            }
            return Ok(Step::Answer(self.blocked(Undecided::new(
                left,
                right,
                unknown,
                Some(side),
                fit,
                self.comparisons.levels_aside > 0,
            ))));
        }
        // A held call whose arguments wait on an unknown, against a number,
        // where it is an atom until they are closed: it waits on the
        // unknown, as a call stuck on one does.
        if mode != Mode::AsWritten {
            let met = self.state().region().met_mark();
            if let Some(unknown) = self.held_against_number(left, right)? {
                return Ok(Step::Answer(self.blocked_on(unknown)?));
            }
            // Where it answers none, what it read is no part of the answer.
            self.state_mut().values().unmet(met);
        }
        // What a member with no body gives is read by a rule on it.
        if mode != Mode::AsWritten {
            let read_left = self.declared_call_read(left)?;
            let read_right = self.declared_call_read(right)?;
            if read_left.is_some() || read_right.is_some() {
                return Ok(Step::Pair {
                    before: Conversion::Equal,
                    left: read_left.unwrap_or(left),
                    right: read_right.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
        }
        if mode != Mode::AsWritten
            && let Some(next) = self.compare_literals(rests, left, right, mode)?
        {
            return Ok(next);
        }
        let waits = |value: Value| match value.blocking() {
            Blocking::OnAVariable(_) => true,
            Blocking::Whole | Blocking::OnAnUnknown | Blocking::Suspended => false,
        };
        match (waits(left), waits(right)) {
            (true, true) => return self.compare_waiting(rests, left, right, mode, fit),
            (true, false) => return self.compare_with_waiting(rests, left, right, mode, false),
            (false, true) => return self.compare_with_waiting(rests, right, left, mode, true),
            (false, false) => {}
        }
        if mode != Mode::AsWritten
            && let Some(step) = self.compare_equalities(rests, left, right, mode)?
        {
            return Ok(step);
        }
        // A row type against a function type, or another row type: binder
        // by binder, then the two results.
        if left.as_it_stands().over().is_some() || right.as_it_stands().over().is_some() {
            return Ok(match (self.binders_of(left)?, self.binders_of(right)?) {
                (Some(one), Some(other)) => self.telescopes_begin(rests, one, other, true, mode)?,
                _ => Step::Answer(self.different()),
            });
        }
        // A member applied, of any kind, against another.
        let region = self.state().region();
        if let Some(left) = left.as_it_stands().application(region) {
            let Some(right) = right.as_it_stands().application(region) else {
                return Ok(Step::Answer(self.different()));
            };
            // Two proofs are one, with or without the shortcut that
            // asks it before either is opened (`single`).
            if self.state().gives_proof(self.work(), left.global())
                && self.state().gives_proof(self.work(), right.global())
            {
                return Ok(Step::Answer(Conversion::Equal));
            }
            if !self.state().same_global(left.global(), right.global()) {
                // An array is the list of its cells: it fits a list
                // of the contents of its element.
                if fit {
                    let met = self.state().region().met_mark();
                    if let Some(next) = self.array_as_cells(left, right, mode)? {
                        return Ok(next);
                    }
                    self.state_mut().values().unmet(met);
                }
                return Ok(Step::Answer(self.different()));
            }
            let (Some(left_given), Some(right_given)) = (left.arguments(), right.arguments())
            else {
                let bare = left.arguments().is_none() && right.arguments().is_none();
                let one = bare && self.rigids_one(left, right, fit)?;
                return Ok(Step::Answer(self.equal_if(one)));
            };
            // The arguments first: two mentions are one where their
            // arguments are. Where the mentions read one instance
            // nothing is asked, and the last pair is left to the loop.
            let (left_at, right_at) = (left.mention().reading(), right.mention().reading());
            let skipped = self.skipped_positions(left.global(), left_given.count())?;
            if left_at == right_at {
                return self.compare_calls(rests, left_given, right_given, mode, skipped);
            }
            let trial = self.trial();
            let then = ArgumentsThen::Mentions {
                left,
                right,
                fit,
                trial,
            };
            return self.arguments_begin(
                rests,
                left_given,
                right_given,
                left_given.count(),
                mode,
                skipped,
                then,
            );
        }
        // Two values of two kinds differ: each kind of the left reads the
        // right as its own kind or answers that.
        let answer = match left {
            Value::Sort(left, left_level) => {
                let Some((right, right_level)) = right.as_it_stands().sort_parts() else {
                    return Ok(Step::Answer(self.different()));
                };
                let levels = if fit {
                    self.levels_at_most(left_level, 0, right_level)?
                } else {
                    self.levels_equal(left_level, right_level)?
                };
                self.equal_if(left == right && levels)
            }
            Value::FunctionType(left) => {
                let Some(right) = right.as_it_stands().function_type() else {
                    return Ok(Step::Answer(self.different()));
                };
                return self.binders_begin(rests, left, right, mode, fit);
            }
            Value::TupleType(left) => {
                let Some(right) = right.as_it_stands().tuple_type() else {
                    return Ok(Step::Answer(self.different()));
                };
                return self.binders_begin(rests, left, right, mode, false);
            }
            Value::Function(left) => {
                let Some(right) = right.as_it_stands().function() else {
                    return Ok(Step::Answer(self.different()));
                };
                return self.compare_functions(left, right, mode);
            }
            Value::Tuple(left) => {
                let Some(right) = right.as_it_stands().tuple() else {
                    return Ok(Step::Answer(self.different()));
                };
                let (left, right) = (
                    self.state().region()[left].fields(),
                    self.state().region()[right].fields(),
                );
                return self.compare_calls(rests, left, right, mode, None);
            }
            // Read before: a member applied, a value that waits, a number
            // or a list.
            Value::Rigid(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => self.different(),
        };
        Ok(Step::Answer(answer))
    }

    /// A pair one of whose values is a number in binary or a list
    /// (`numbers.rs`); none where the pair is compared as any other.
    ///
    /// Two closed numbers are one where their words are. Otherwise the
    /// lesser of the two closed parts is dropped from both, which is
    /// taking `.Successor` off both that many times, and what is left
    /// is compared: so `k + x` against `j + y` costs the words of `k`
    /// and `j`. Two lists are compared value by value, and a list
    /// against a value written with a constructor as that constructor.
    fn compare_literals<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let node = |check: &Self, value| match value {
            Value::Literal(literal) => Some(check.state().region()[literal]),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_) => None,
        };
        let pair = |left, right| Step::Pair {
            before: Conversion::Equal,
            left,
            right,
            mode,
            keeps: false,
        };
        let (left_node, right_node) = (node(self, left), node(self, right));
        if !self.is_natural_literal(left) && !self.is_natural_literal(right) {
            return Ok(match (left_node, right_node) {
                (
                    Some(LiteralNode::Word {
                        negative: left_negative,
                        magnitude: left_magnitude,
                        ..
                    }),
                    Some(LiteralNode::Word {
                        negative: right_negative,
                        magnitude: right_magnitude,
                        ..
                    }),
                ) => {
                    let same = left_negative == right_negative
                        && *self.state().region().words(left_magnitude)
                            == *self.state().region().words(right_magnitude);
                    Some(Step::Answer(self.equal_if(same)))
                }
                (
                    Some(LiteralNode::List {
                        items: ListItems::Each(left_items),
                        ..
                    }),
                    Some(LiteralNode::List {
                        items: ListItems::Each(right_items),
                        ..
                    }),
                ) => Some(if left_items.count() == right_items.count() {
                    self.compare_calls(rests, left_items, right_items, mode, None)?
                } else {
                    Step::Answer(self.different())
                }),
                // One item repeated as many times on each side is that
                // item on each side; any other pair with a repeat is
                // compared a copy at a time.
                (
                    Some(LiteralNode::List {
                        items:
                            ListItems::Repeated {
                                item: left_item,
                                count: left_count,
                            },
                        ..
                    }),
                    Some(LiteralNode::List {
                        items:
                            ListItems::Repeated {
                                item: right_item,
                                count: right_count,
                            },
                        ..
                    }),
                ) if *self.state().region().words(left_count)
                    == *self.state().region().words(right_count) =>
                {
                    let (left_items, right_items) = self.evaluating(|machine, _| {
                        Ok::<_, Wrong>((
                            machine.run_of(&[left_item]),
                            machine.run_of(&[right_item]),
                        ))
                    })?;
                    Some(self.compare_calls(rests, left_items, right_items, mode, None)?)
                }
                (Some(LiteralNode::List { .. }), Some(LiteralNode::List { .. })) => Some(pair(
                    self.evaluating(|machine, work| machine.constructor_form(work, left))?,
                    self.evaluating(|machine, work| machine.constructor_form(work, right))?,
                )),
                (Some(LiteralNode::List { .. }), None)
                    if right
                        .as_it_stands()
                        .constructor_applied(self.state().region())
                        .is_some() =>
                {
                    Some(pair(
                        self.evaluating(|machine, work| machine.constructor_form(work, left))?,
                        right,
                    ))
                }
                (None, Some(LiteralNode::List { .. }))
                    if left
                        .as_it_stands()
                        .constructor_applied(self.state().region())
                        .is_some() =>
                {
                    Some(pair(
                        left,
                        self.evaluating(|machine, work| machine.constructor_form(work, right))?,
                    ))
                }
                _ => None,
            });
        }
        let Some(cancelled) = self.cancelled(left, right)? else {
            return Ok(None);
        };
        // What is left of two closed numbers, or of a closed number
        // against more than a value: zero is never more than anything.
        let Some(Cancelled {
            one,
            other,
            left: left_now,
            right: right_now,
            dropped,
        }) = cancelled
        else {
            return Ok(Some(Step::Answer(self.different())));
        };
        // A value that waits against a number above it, with nothing
        // dropped and no unknown to solve, is another value.
        let waits = |check: &Self, value: Value| {
            value.as_it_stands().literal().is_none() && check.state().flexible(value).is_none()
        };
        Ok(Some(
            if !dropped
                && ((waits(self, left_now) && !other.closed().is_empty())
                    || (waits(self, right_now) && !one.closed().is_empty())
                    || (waits(self, left_now) && other.rest().is_none())
                    || (waits(self, right_now) && one.rest().is_none()))
            {
                Step::Answer(self.different())
            } else {
                pair(left_now, right_now)
            },
        ))
    }

    /// An `Array(T, n)` against a `List` of `Content(T)`, where the
    /// first is to fit the second (`language/memory.md`, Arrays): the
    /// pair of the two element types, or the `Content(T)` a run that
    /// has unknowns writes where the list is of an unknown. None where
    /// the two are no such pair.
    fn array_as_cells<A: Difference>(
        &mut self,
        array: crate::value::RigidNode,
        list: crate::value::RigidNode,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let is_array = matches!(
            self.known_name(array.global()),
            Some(Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            })
        );
        if !is_array || self.known_name(list.global()) != Some(Known::List) {
            return Ok(None);
        }
        let (Some(array_given), Some(list_given)) = (array.arguments(), list.arguments()) else {
            return Ok(None);
        };
        if array_given.count() != 2 || list_given.count() != 1 {
            return Ok(None);
        }
        let held = self
            .state()
            .region()
            .argument(array_given, 0)
            .ok_or(Wrong::malformed())?;
        let of = self
            .state()
            .region()
            .argument(list_given, 0)
            .ok_or(Wrong::malformed())?;
        let of = self.evaluating(|machine, work| machine.force(work, of))?;
        let content = if self.state().flexible(of).is_some() {
            match self.library_applied(
                luminus_work::stated::StatedRow::Alone(Known::Content),
                Known::Content,
                &[held],
            )? {
                Some(content) => content,
                None => return Ok(None),
            }
        } else {
            let read = self.weak_head(of)?.as_it_stands();
            match self
                .known_member_of(read)?
                .map(|(known, _, given)| (known, given))
            {
                Some((Known::Content, given)) if given.len() == 1 => {
                    return Ok(Some(Step::Pair {
                        before: Conversion::Equal,
                        left: held,
                        right: given[0],
                        mode,
                        keeps: false,
                    }));
                }
                _ => return Ok(None),
            }
        };
        Ok(Some(Step::Pair {
            before: Conversion::Equal,
            left: content,
            right: of,
            mode,
            keeps: false,
        }))
    }

    /// What a reading that began at `start` rested on that may change:
    /// whether it read what a refinement gave, and an unknown it met
    /// unsolved that is still not solved. O(1) where it met none.
    pub fn rests_on(&self, start: crate::value::ReadingStart) -> RestsOn {
        RestsOn {
            refined: self.state().region().read_refined_since(start),
            unknown: self.met_unsolved(start, None),
        }
    }

    /// The deepest refinement in force a reading that began at `start`
    /// read: what it found holds wherever that one is in force.
    pub fn read_under(&self, start: crate::value::ReadingStart) -> crate::value::ReadUnder {
        self.state().region().read_under(start)
    }

    /// The first unknown a reading that began at `start` met unsolved,
    /// other than `other_than`, that is still not solved: what its
    /// answer waits on. O(1) where it met none.
    pub fn met_unsolved(
        &self,
        start: crate::value::ReadingStart,
        other_than: Option<Unknown>,
    ) -> Option<Unknown> {
        self.state()
            .region()
            .met_since(start)
            .iter()
            .copied()
            .find(|&unknown| Some(unknown) != other_than && self.work().solution(unknown).is_none())
    }

    /// Every unknown a reading that began at `start` met unsolved that is
    /// still not solved, in the order met: all its answer rests on of the
    /// unknowns. O(what it met).
    pub fn rested_on(&self, start: crate::value::ReadingStart) -> Vec<Unknown> {
        let mut out: Vec<Unknown> = Vec::new();
        for &unknown in self.state().region().met_since(start) {
            if self.work().solution(unknown).is_none() && !out.contains(&unknown) {
                out.push(unknown);
            }
        }
        out
    }

    /// Where a reading begins, for `rests_on` and `different_since`.
    pub fn reading_starts(&mut self) -> crate::value::ReadingStart {
        self.state_mut().values().reading_starts()
    }

    /// What a reading that began at `start` read that may change, for an
    /// answer to be kept with (`answers.rs`).
    pub(crate) fn reads_since(
        &self,
        start: crate::value::ReadingStart,
    ) -> Option<crate::answers::Reads> {
        self.state().reads_since(self.work(), start)
    }

    /// Forgets the unknowns met and the refinements read so far: no
    /// reading is open, as at the head of a statement or a stage of
    /// whoever drives the rules. A reading of a rule begins and ends
    /// inside the rule, and none is open across a bracket, so a call at
    /// the wrong time changes only what a reading the driver opened rests
    /// on (`reading_starts`): its own memos and searches, whose answers
    /// the rules check, never an answer of a rule.
    pub fn forget_met(&mut self) {
        self.state_mut().values().forget_met();
    }

    /// How many unknowns the readings in work have met so far, for a
    /// memo filled inside a reading to take back what it met
    /// (`unmet_since`). O(1).
    pub fn met_so_far(&self) -> crate::value::MetMark {
        self.state().region().met_mark()
    }

    /// Takes back the unknowns met since a mark: what a memo filled
    /// inside a reading read, which no answer of that reading rests on.
    /// O(1).
    pub fn unmet_since(&mut self, mark: crate::value::MetMark) {
        self.state_mut().values().unmet(mark);
    }

    /// Keeps of the unknowns met those made before the first `made`: an
    /// attempt given up drops those it made, and keeps what its answer
    /// rests on. As `forget_met`, a wrong `made` changes only what the
    /// driver's own readings rest on.
    pub fn keep_met_made_before(&mut self, made: usize) {
        use luminus_work::entries::Numbered as _;
        self.state_mut()
            .values()
            .keep_met(|unknown| unknown.number() < made);
    }

    /// That two values differ, as the turn of conversion in work found:
    /// stuck where that turn met an unknown not solved yet, and in a
    /// turn that compares as written, which only says that the two are
    /// not shown one, different.
    pub(crate) fn different<A: Difference>(&mut self) -> Conversion<A> {
        self.different_after(self.comparing.filter(|turn| !turn.as_written))
    }

    /// That two values differ, as a reading that began at `start` found:
    /// blocked where it met an unknown not solved yet, on the pair that
    /// was read.
    pub fn different_since(
        &mut self,
        start: crate::value::ReadingStart,
        left: Value,
        right: Value,
    ) -> Conversion {
        self.different_after(Some(Comparing {
            start,
            as_written: false,
            left,
            right,
            fit: false,
        }))
    }

    /// The one maker of `No`: blocked where the reading of `read` met an
    /// unknown not solved yet, and apart where it met none or where there
    /// is no reading, a turn that compares as written.
    // tidy(decides no_made): the one maker of a difference, from the reading that found it
    fn different_after<A: Difference>(&mut self, read: Option<Comparing>) -> Conversion<A> {
        match read.and_then(|read| Some((read, self.rests_on(read.start).unknown?))) {
            Some((read, unknown)) => self.blocked(Undecided::new(
                read.left,
                read.right,
                unknown,
                None,
                read.fit,
                self.comparisons.levels_aside > 0,
            )),
            None => Conversion::Apart(A::made(No { made: () })),
        }
    }

    /// The pair of the turn in work, blocked on `unknown`, which a part of
    /// its comparison waits on.
    fn blocked_on<A: Difference>(&mut self, unknown: Unknown) -> Answer<Conversion<A>> {
        let Some(turn) = self.comparing else {
            return Err(Wrong::malformed());
        };
        Ok(self.blocked(Undecided::new(
            turn.left,
            turn.right,
            unknown,
            None,
            turn.fit,
            self.comparisons.levels_aside > 0,
        )))
    }

    /// A mark of what a comparison that is tried keeps: the facts about
    /// levels and the pairs found equal.
    fn trial(&mut self) -> Trial {
        Trial {
            facts: self.kept().map(|kept| kept.mark()),
            pairs: self.conversion_memos.pairs.mark(),
            met: self.state().region().met_mark(),
        }
    }

    /// Gives up what a comparison kept since a mark.
    fn give_up(&mut self, trial: Trial) {
        let Trial {
            facts,
            pairs,
            // What it read stays read: the answer comes of it.
            met: _,
        } = trial;
        self.give_up_kept(facts, pairs);
    }

    fn give_up_kept(
        &mut self,
        facts: Option<luminus_levels::Mark>,
        pairs: crate::answers::AnswersMark,
    ) {
        if let (Some(kept), Some(facts)) = (self.kept(), facts) {
            kept.back(facts);
        }
        self.conversion_memos.pairs.truncate(pairs);
    }

    /// Gives up a comparison tried first, whose answer is not the one
    /// given: what it kept, and what it read, which no answer rests on,
    /// since the answer comes of what is compared after it.
    fn passed_over(&mut self, trial: Trial) {
        let Trial { facts, pairs, met } = trial;
        self.give_up_kept(facts, pairs);
        self.state_mut().values().unmet(met);
    }

    /// Whether a value is known, with no type found, to be of a type
    /// all of whose values convert: a variable of a type known at its head
    /// to have one value (`single_type`), what a lemma or a constructor of a proposition
    /// gives, and a call or a field of one of those. O(1) beside the walk
    /// of the type of a variable, which is kept.
    // tidy(decides plain): a call or a field of a proof is a proof
    pub(crate) fn single(&mut self, value: Value) -> Answer<bool> {
        if let Some(node) = value.as_it_stands().application(self.state().region()) {
            return Ok(self.state().gives_proof(self.work(), node.global()));
        }
        let head = match value {
            Value::Local(local) => Head::Local(local),
            Value::Neutral(neutral) => {
                let node = self.state().region()[neutral];
                if !node.plain() {
                    return Ok(false);
                }
                node.head()
            }
            // A member applied is read above.
            Value::Rigid(_)
            | Value::Constructed(_)
            | Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return Ok(false),
        };
        match head {
            Head::Local(local) => {
                let type_ = self.state().region()[local].type_();
                match self.single_type(type_) {
                    Ok(one) => Ok(one),
                    Err(Refusal::Stuck(_) | Refusal::Wrong(Wrong::NotAType)) => Ok(false),
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
                }
            }
            Head::Definition(mention) => {
                Ok(self.state().gives_proof(self.work(), mention.global()))
            }
            Head::Member(rigid) => {
                let global = self.state().region()[rigid].global();
                Ok(self.state().gives_proof(self.work(), global))
            }
            Head::Ap(_) | Head::Decided(_) => Ok(true),
            Head::Unknown(_) | Head::Cast(_) | Head::Join(..) | Head::Unopened(_) => Ok(false),
        }
    }

    /// Whether a type is known at its head to have one value: a
    /// proposition by its class, which is kept, and a declared former by
    /// the walk of `OneValue` (`one_value_type`), which there reads its
    /// instance. Any other type of one value, a record or a function type
    /// into one, is told by that walk once two values would differ
    /// (`unless_one_value`): asked here of the type of every variable,
    /// the walk would read every field of every record the comparison
    /// meets, and a chain of records through values to the bound of the
    /// stack. O(1) past the class and the instance.
    pub(crate) fn single_type(&mut self, type_: Value) -> Result<bool, Refusal> {
        let (type_, shape) = self.shape_of(type_)?;
        match shape {
            Shape::Unknown(unknown) => Err(Refusal::Stuck(unknown)),
            Shape::Declared(..) => self.one_value_walk(type_),
            Shape::Sort
            | Shape::Function(_)
            | Shape::Row
            | Shape::Tuple(_)
            | Shape::Former(_)
            | Shape::Ahead(_)
            | Shape::Branches(_)
            | Shape::Waiting => Ok(self.class_of(type_)?.proposition),
        }
    }

    /// The positions of the arguments of a member that are declared of
    /// a proposition or of a declared former of one value: where they start in the region's
    /// run of them, where the member takes `count` arguments and one at
    /// least is such. Found once for each member in a check, O(its
    /// binders).
    fn skipped_positions(&mut self, global: Global, count: u32) -> Answer<Option<u32>> {
        let key = (global.source(), global.member());
        if self.limits().tuning.shortcuts.kept
            && let Some(&(start, length, any)) = self.conversion_memos.skipped.get(&key)
        {
            return Ok((any && length == count).then_some(start));
        }
        let declared = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let mut positions = Vec::new();
        if let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() {
            let mut telescope = self.telescope_of(closure)?;
            while telescope.given() < telescope.count() {
                let type_ = self.parameter(&telescope)?;
                match self.single_type(type_) {
                    Ok(one) => positions.push(one),
                    // Not known yet: nothing is kept.
                    Err(luminus_work::run::Refusal::Stuck(_)) => return Ok(None),
                    Err(
                        luminus_work::run::Refusal::Wrong(wrong)
                        | luminus_work::run::Refusal::Differs(wrong, _),
                    ) => return Err(wrong),
                }
                self.bind(&mut telescope)?;
            }
        }
        let start = self.conversion_memos.skipped_positions.len() as u32;
        let (length, any) = (positions.len() as u32, positions.contains(&true));
        self.conversion_memos.skipped_positions.extend(positions);
        self.conversion_memos
            .skipped
            .insert(key, (start, length, any));
        Ok((any && length == count).then_some(start))
    }

    /// Whether the pair of arguments at a position is not compared: the
    /// position is declared of a proposition, and neither is an unknown
    /// that the comparison could solve.
    fn skips(&self, skipped: Option<u32>, position: u32, pair: [Value; 2]) -> bool {
        skipped.is_some_and(|start| {
            self.conversion_memos.skipped_positions[(start + position) as usize]
                && !pair
                    .iter()
                    .any(|value| value.as_it_stands().unknown().is_some())
        })
    }

    /// The binders of a type that is read as a function type: a function
    /// type, or a row type.
    pub(crate) fn binders_of(
        &mut self,
        type_: Value,
    ) -> Answer<Option<crate::types::telescope::Telescope>> {
        Ok(match type_ {
            Value::FunctionType(closure) => Some(self.telescope_of(closure)?),
            Value::Over(over) => Some(self.over_telescope(over)?),
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Literal(_) => None,
        })
    }

    /// Whether two mentions of one `type`, former or constructor are one:
    /// a former fits another where its covariant levels are at most the
    /// other's.
    pub(crate) fn rigids_one(
        &mut self,
        left: crate::value::RigidNode,
        right: crate::value::RigidNode,
        fit: bool,
    ) -> Answer<bool> {
        let former = self
            .state()
            .declaration(self.work(), left.global())
            .and_then(Declaration::former)
            .is_some();
        let kind = if fit && former {
            OneKind::Fits
        } else {
            OneKind::Mentions
        };
        self.mentions_one(left.mention(), right.mention(), kind)
    }

    /// Whether a value that waits is a call of its head.
    // tidy(decides spine_step): whether the head is a call, for which side opens first
    fn is_call(&self, value: Value) -> bool {
        let Some(mut neutral) = value.as_it_stands().neutral() else {
            return false;
        };
        loop {
            let node = self.state().region()[neutral];
            match node.of() {
                Some(of) => neutral = of,
                None => {
                    return node
                        .elimination()
                        .and_then(Elimination::arguments)
                        .is_some();
                }
            }
        }
    }

    /// What a member with no body gives at its arguments, read by a
    /// rule of computation on the member. O(1) where it has none.
    fn declared_call_read(&mut self, value: Value) -> Result<Option<Value>, Wrong> {
        let Some(member) = value.as_it_stands().member_applied(self.state().region()) else {
            return Ok(None);
        };
        if let crate::reduction::rules_of_computation::Reading::Read(read) =
            self.rule_step(value)?
        {
            return Ok(Some(read));
        }
        // A call used whole whose result names its value, or is one side
        // of a decision (`equation.rs`).
        self.nested(|check| check.declared_value(value, member))
    }

    /// The unknown not solved yet that an argument of the held call at the
    /// bottom of the spine of `neutral` holds: once it is solved the call
    /// may be closed, so what read it as open waits on it. O(the
    /// arguments).
    fn held_waits(&mut self, neutral: Neutral) -> Result<Option<Unknown>, Wrong> {
        let spine = self.spine(neutral);
        let Some(call) = self.definition_called(&spine) else {
            return Ok(None);
        };
        if !self
            .state()
            .only_when_closed(self.work(), call.mention.global())
        {
            return Ok(None);
        }
        for position in 0..call.arguments.count() {
            let argument = self
                .state()
                .region()
                .argument(call.arguments, position)
                .ok_or(Wrong::malformed())?;
            if let Some(unknown) = self.unknown_held(argument)? {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// The unknown a held call on one side waits on, where the other side
    /// is a number: none where neither side is such a call, or its
    /// arguments hold none. O(1) where no head is held.
    fn held_against_number(&mut self, left: Value, right: Value) -> Result<Option<Unknown>, Wrong> {
        for (one, other) in [(left, right), (right, left)] {
            let Some(neutral) = one.as_it_stands().neutral() else {
                continue;
            };
            let Some(held) = self.state().region()[neutral].head().definition() else {
                continue;
            };
            if self.state().only_when_closed(self.work(), held.global())
                && self.is_arithmetic(other)
                && let Some(unknown) = self.held_waits(neutral)?
            {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// A call of a definition stated to unfold only on closed arguments,
    /// at the bottom of the spine of `neutral`, opened one step and
    /// eliminated again by what waits on it: where its arguments are
    /// closed, to its weak head, kept in the cell of the call, or, where
    /// `anyway`, whatever its arguments, a step not kept. A call whose
    /// list waits on an unknown, which the machine keeps
    /// (`evaluate.rs`, `waits_by_its_list`), opens so too, a step not
    /// kept: a comparison reads the `match` the unknown decides, and no
    /// value keeps it. None where the bottom is no such call or its
    /// arguments are not closed.
    ///
    /// Time: the walk of the arguments, to the first that is not closed,
    /// then one step and one elimination for each level of the spine.
    pub(crate) fn held_step(
        &mut self,
        neutral: Neutral,
        anyway: bool,
    ) -> Result<Option<Value>, Wrong> {
        let spine = self.spine(neutral);
        match self.held_call(&spine, anyway)? {
            Some(stepped) => Ok(Some(self.stepped_value(&spine, stepped)?)),
            None => Ok(None),
        }
    }

    /// The step of `held_step` over a spine (`spine.rs`): the call at
    /// the bottom, opened one step, its weak head kept in its cell where
    /// its arguments are closed.
    pub(crate) fn held_call(
        &mut self,
        spine: &Spine,
        anyway: bool,
    ) -> Result<Option<Stepped>, Wrong> {
        let Some(DefinitionCalled {
            at,
            head: of,
            mention,
            arguments,
        }) = self.definition_called(spine)
        else {
            return Ok(None);
        };
        let only_when_closed = self.state().only_when_closed(self.work(), mention.global());
        let waits = !only_when_closed
            && self.evaluating(|machine, work| machine.waits_by_its_list(work, of, arguments))?;
        if !only_when_closed && !waits {
            return Ok(None);
        }
        if only_when_closed && !anyway {
            for position in 0..arguments.count() {
                let argument = self
                    .state()
                    .region()
                    .argument(arguments, position)
                    .ok_or(Wrong::malformed())?;
                if !self.is_closed(argument)? {
                    return Ok(None);
                }
            }
        }
        let Some(function) = self.evaluating(|machine, work| machine.unfolded(work, of))? else {
            return Ok(None);
        };
        let value = self.evaluating(|machine, work| {
            machine.eliminate_value(work, function, Elimination::Apply(arguments))
        })?;
        if anyway || waits {
            return Ok(Some(Stepped::given(at + 1, value)));
        }
        // Its weak head is kept, not its step: a closed call met again,
        // as `rest` twice in `bitwise`, is then computed once.
        let value = self.weak_head(value)?;
        Ok(Some(Stepped::kept(spine, at, value)))
    }

    /// A call of a function the rules compute whose operand a rule that
    /// compares opens, as a float that a declared function gives
    /// (`equation.rs`): the call at the bottom of the spine again at the
    /// operands opened, which the machine then computes. None where no
    /// operand opens to a number, a word or a float literal. Time: the
    /// operands.
    pub(crate) fn operands_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        let found = spine.nodes().iter().enumerate().find_map(|(at, &node)| {
            Some((
                at,
                node,
                self.evaluating(|machine, work| machine.computed_call(work, node))?,
            ))
        });
        let Some((at, neutral, call)) = found else {
            return Ok(None);
        };
        let given = crate::evaluate::State::arguments_given(&call);
        let mut values = Vec::with_capacity(given as usize);
        let mut opened = false;
        for position in 0..given {
            let mut value = self.state().argument_of(&call, position)?;
            if (call.first()..call.first() + call.operands()).contains(&position) {
                let head = self.weak_head(value)?;
                if head.as_it_stands().neutral().is_none()
                    || self
                        .evaluating(|machine, work| machine.float_bits(work, head))
                        .is_some()
                {
                    opened |=
                        head != self.evaluating(|machine, work| machine.force(work, value))?;
                    value = head;
                }
            }
            values.push(value);
        }
        if !opened {
            return Ok(None);
        }
        let node = self.state().region()[neutral];
        let arguments = self.state_mut().run_of(&values);
        let value = self.state_mut().values().neutral(
            node.head(),
            node.of(),
            Some(Elimination::Apply(arguments)),
        );
        Ok(Some(Stepped::given(at + 1, value)))
    }

    /// An array where code runs that repeats an item a count that was no
    /// closed number as it stood (`evaluate.rs`, `array`): its count
    /// computed, and the array again at it, the list where it is a closed
    /// number. In a copy the keys are closed, so `[e; n + 1]` is a list
    /// there. Where the count stays open it is the list of that many
    /// copies, the call of `replicate` the block states it read
    /// (`Known::Replicate`), which is what `[e; n]` is where nothing runs
    /// (`language/values.md`, Lists and arrays): the two are one array.
    /// None where the block states none. Time: the count's weak head, and
    /// the array.
    pub(crate) fn repeated_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        let Some(closure) = self.state().region()[spine.lowest()].head().unopened() else {
            return Ok(None);
        };
        let closure = self.state().region()[closure];
        let Some(count) = self.evaluating(|machine, work| machine.repeated_count(work, closure))?
        else {
            return Ok(None);
        };
        let copies = match self.closed_natural(count)? {
            Some(count) => crate::evaluate::Copies::Closed(count),
            None => {
                let Some((_, replicate)) =
                    self.stated_mention(luminus_terms::Stating::Replicate, None)?
                else {
                    return Ok(None);
                };
                crate::evaluate::Copies::Open { count, replicate }
            }
        };
        match self.evaluating(|machine, work| machine.array_at(work, closure, copies))? {
            Value::Neutral(neutral)
                if self.state().region()[neutral].head().unopened().is_some() =>
            {
                Ok(None)
            }
            value @ (Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_)) => Ok(Some(Stepped::kept(spine, 0, value))),
        }
    }

    /// A neutral with its head opened; none where its head does not
    /// open. A call that is stuck is read by a rule of computation
    /// before it is opened to what it waits on (`rules_of_computation.rs`).
    ///
    /// A neutral that nothing opens is marked whole with the levels under
    /// it while what it read holds (`spine.rs`, Whole), and one that
    /// waits on its head is told so by its head
    /// (`State::waits_on_its_head`): finding it out walks its spine to
    /// the head, and a comparison of two spines asks at each level, the
    /// square of the depth where each level walked.
    fn opened_neutral(&mut self, neutral: Neutral) -> Result<Option<Value>, Wrong> {
        if self.state().waits_on_its_head(self.work(), neutral)
            || self.evaluating(|machine, work| machine.waits(work, neutral, true))
        {
            return Ok(None);
        }
        let start = self.reading_starts();
        if let Some(read) = self.rule_step_where_stuck(neutral)? {
            return Ok(Some(read));
        }
        if let Some(called) = self.called_with_its_function_stepped(neutral)? {
            return Ok(Some(called));
        }
        if let Some(opened) = self.evaluating(|machine, work| machine.stepped(work, neutral))? {
            return Ok(Some(opened));
        }
        let opened = self.compared_step(neutral)?;
        if opened.is_none() {
            self.waits_whole(neutral, start);
        }
        Ok(opened)
    }

    /// A call whose function is taken out of another value, as the field
    /// of an instance, `order_of_natural.LessOrEqual(i, j)`, opened one
    /// step: its function opened one step, then called. The function's
    /// cell may hold its weak head (`NeutralNode::whole`), which opens
    /// the definition the field holds too, so a step through that cell
    /// would pass over the call of that definition, `NaturalLessOrEqual(i,
    /// j)`, which a reader by the head and a rule of computation read.
    /// This is Lean's step through an instance (`Meta/WHNF.lean`,
    /// `unfoldProjInst?`, then `whnfCore`): the projection is reduced
    /// and the constant it gives is left unopened. None for any other
    /// neutral, and where the function does not open.
    ///
    /// Time: one step of the function, each time it is asked, and one
    /// call.
    fn called_with_its_function_stepped(
        &mut self,
        neutral: Neutral,
    ) -> Result<Option<Value>, Wrong> {
        let node = self.state().region()[neutral];
        let (Some(of), Some(arguments)) = (
            node.of(),
            node.elimination().and_then(Elimination::arguments),
        ) else {
            return Ok(None);
        };
        // A definition alone, or a local or an unknown alone, is the
        // call's own head: its step is the call's.
        let function = self.state().region()[of];
        if function.elimination().is_none() {
            return Ok(None);
        }
        let Some(stepped) = self.evaluating(|machine, work| machine.stepped(work, of))? else {
            return Ok(None);
        };
        let called = self.evaluating(|machine, work| {
            machine.eliminate_value(work, stepped, Elimination::Apply(arguments))
        })?;
        Ok(Some(called))
    }

    /// A value that waits, opened one step: a binding as its value, and a
    /// neutral with its head opened.
    pub(crate) fn opened_value(&mut self, value: Value) -> Result<Option<Value>, Wrong> {
        match value.blocking() {
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Local(local),
            ) => Ok(self.state_mut().opened_local(local)),
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Neutral(neutral),
            ) => self.opened_neutral(neutral),
            luminus_values::value::Blocking::Whole
            | luminus_values::value::Blocking::OnAnUnknown
            | luminus_values::value::Blocking::Suspended => Ok(None),
        }
    }

    fn head(&self, value: Value) -> Option<Head> {
        match value.blocking() {
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Local(local),
            ) => Some(Head::Local(local)),
            luminus_values::value::Blocking::OnAVariable(
                luminus_values::value::StuckOn::Neutral(neutral),
            ) => Some(self.state().region()[neutral].head()),
            luminus_values::value::Blocking::Whole
            | luminus_values::value::Blocking::OnAnUnknown
            | luminus_values::value::Blocking::Suspended => None,
        }
    }

    /// The function type a value is cast to, where the value is a cast
    /// alone that waits and the type it is cast to is a function type.
    fn cast_to_function(&mut self, value: Value) -> Answer<Option<Closure>> {
        let Some(neutral) = value.as_it_stands().neutral() else {
            return Ok(None);
        };
        let node = self.state().region()[neutral];
        let (Some(cast), None) = (node.head().cast(), node.of()) else {
            return Ok(None);
        };
        let to = self.state().region()[cast].to();
        Ok(self.weak_head(to)?.as_it_stands().function_type())
    }

    /// A value that waits, opened for a comparison of two that wait.
    ///
    /// A call of a definition, and a binding, are opened one step: the
    /// comparison may then find the two to be one as written, which is
    /// what opening the higher definition first is for (Lean,
    /// `lazy_delta_reduction_step`, which steps only a constant at the
    /// head of an application). A value that waits through a spine, a
    /// `match`, a field or a sequence over what waits, is opened to its
    /// weak head: its eliminations each run once on what the head comes
    /// to (`evaluate.rs`, `towards_weak_head`). One step at a time would
    /// build every level of the spine again at each step of its head,
    /// the square of its depth where the head goes on as deep; Lean and
    /// Rocq never step under a `match` either (`reduce_recursor` takes
    /// the weak head of the major premise; `cClosure.ml` keeps the
    /// stack and opens the head). Once a comparison opens every
    /// definition it meets, nothing is tried as written again, and both
    /// sides are opened so too.
    ///
    /// Time: for a spine, the steps of its head and one elimination a
    /// level; O(1) and one new value for a call.
    // tidy(decides opened_value): a side of a comparison opened: conversion's own step
    fn opened_side(&mut self, value: Value, mode: Mode) -> Result<Option<Value>, Wrong> {
        let spine = match value.as_it_stands().neutral() {
            Some(neutral) => {
                let node = self.state().region()[neutral];
                node.of()
                    .is_some_and(|of| self.state().region()[of].of().is_some())
            }
            None => false,
        };
        if !spine && mode != Mode::Opened {
            return self.opened_value(value);
        }
        let weak = self.weak_head(value)?;
        Ok((weak != value).then_some(weak))
    }

    /// The outermost case of a value that waits, as it stands, and how
    /// many eliminations stand above it; none where its spine holds no
    /// case. O(that count).
    pub(crate) fn outermost_case(&self, value: Value) -> Option<((Closure, u32), u32)> {
        let mut neutral = value.as_it_stands().neutral()?;
        let mut depth = 0;
        loop {
            let node = self.state().region()[neutral];
            if let Some(case) = node.elimination().and_then(Elimination::case) {
                return Some((case, depth));
            }
            neutral = node.of()?;
            depth += 1;
        }
    }

    /// Whether a value is a `match` that waits: a case stands in its
    /// spine, and its weak head holds that same case at the same place,
    /// waiting on no unknown. A case that waits is taken up where it
    /// stopped (`evaluate.rs`, `sequence_taken_up`), so the weak head is
    /// then the value with what the case was given opened, which says
    /// nothing the value as it stands does not: conversion compares it as
    /// it stands, by the value its case was given, as Lean's `whnfCore`
    /// gives a matcher that `reduceMatcher?` finds stuck back as written,
    /// over its discriminant (`src/Lean/Meta/WHNF.lean`). So `match
    /// pick(b) + 0` is compared with `match pick(b)` by `pick(b) + 0`,
    /// which the reading of numbers reads, and not by the body of the
    /// sum. O(the spine) beside the weak head, which is kept.
    fn waiting_match(&mut self, value: Value) -> Answer<bool> {
        if self.outermost_case(value).is_none() {
            return Ok(false);
        }
        Ok(self.compared_head(value)?.1)
    }

    /// A value at its head as conversion compares it, and whether it is
    /// a `match` that waits (`waiting_match`): such a value as it stands,
    /// any other at its weak head. Kept for a neutral with a case in it,
    /// with what it read: a turn reads it, then the comparison of the
    /// two that wait. O(the spine) beside the weak head, the first time.
    pub(crate) fn compared_head(&mut self, value: Value) -> Answer<(Value, bool)> {
        let Some(case) = self.outermost_case(value) else {
            return Ok((self.weak_head(value)?, false));
        };
        let neutral = value.as_it_stands().neutral().ok_or(Wrong::malformed())?;
        if self.limits().tuning.shortcuts.compared_heads
            && let Some(kept) = {
                let (memos, work) = self.memos_and_writer();
                memos
                    .compared_heads
                    .get(neutral, |unknown| work.solution(unknown).is_none())
            }
        {
            return Ok(self.state_mut().values().answer(kept));
        }
        let start = self.reading_starts();
        let weak = self.weak_head(value)?;
        let waits =
            self.state().flexible(weak).is_none() && self.outermost_case(weak) == Some(case);
        let head = if waits { value } else { weak };
        let reads = self.reads_since(start);
        self.conversion_memos
            .compared_heads
            .keep(neutral, (head, waits), reads);
        Ok((head, waits))
    }

    /// When the head of a value that waits is opened, among heads that
    /// open: a binding before a definition, the binding bound later first,
    /// and the definition of greater height first. None for a head that
    /// never opens.
    fn opening_order(&self, head: Head) -> Option<(u8, u32)> {
        match head {
            Head::Local(local) => self.state().region()[local]
                .value()
                .map(|_| (1, local.made().count())),
            Head::Definition(mention) => {
                Some((0, self.state().height(self.work(), mention.global())))
            }
            // A cast is tried before anything around it is opened.
            Head::Cast(_) => Some((2, 0)),
            // A join point opens as a binding of its scope does.
            Head::Join(..) => Some((1, 0)),
            Head::Unknown(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Member(_)
            | Head::Unopened(_) => None,
        }
    }

    /// The fields of the type of a value that waits, where that type is a
    /// record.
    // tidy(decides type_of_waiting): the record a projection reads its field through
    pub(crate) fn record_of(
        &mut self,
        waiting: Value,
    ) -> Answer<Option<crate::types::telescope::Record>> {
        match self.type_of_waiting(waiting)? {
            Some(type_) => {
                let read = self.weak_head(type_)?.as_it_stands();
                self.record_read(read)
            }
            None => Ok(None),
        }
    }

    /// What two values that wait and differ as written come to: equal
    /// where their type has one value.
    fn unless_one_value<A: Difference>(
        &mut self,
        written: Conversion<A>,
        waiting: Value,
    ) -> Answer<Conversion<A>> {
        if !written.differs() {
            return Ok(written);
        }
        let one = self.waits_at_one_value(waiting)?;
        Ok(self.equal_if(one))
    }

    /// Whether a value that waits is of a type of one value, read off
    /// its type as a comparison finds it (`type_of_waiting`): what makes
    /// two values that wait one (`unless_one_value`), and so what no
    /// value is read as an occurrence of (`occurs_as`). False where its
    /// type is not found.
    // tidy(decides type_of_waiting): whether the type of a value that waits has one value, which
    // conversion and an occurrence ask alike
    fn waits_at_one_value(&mut self, waiting: Value) -> Answer<bool> {
        let Some(type_) = self.type_of_waiting(waiting)? else {
            return Ok(false);
        };
        self.one_value_type(type_)
    }

    /// Equal, or different as the turn in work found (`different`).
    fn equal_if<A: Difference>(&mut self, equal: bool) -> Conversion<A> {
        if equal {
            Conversion::Equal
        } else {
            self.different()
        }
    }

    /// The type of a value that waits: that of its head, then one step
    /// for each elimination. None where the head is an unknown. O(the
    /// eliminations) the first time for a neutral, O(1) after.
    /// The type a declared member gives at its arguments; none where
    /// it is applied and its type is no function type.
    fn member_gives(&mut self, rigid: crate::value::Rigid) -> Answer<Option<Value>> {
        let member = self.state().region()[rigid];
        let declared =
            self.evaluating(|machine, work| machine.declared_type(work, member.mention()))?;
        let Some(given) = member.arguments() else {
            return Ok(Some(declared));
        };
        let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        for position in 0..given.count() {
            let argument = self.state().region().argument(given, position);
            self.give(&mut telescope, argument.ok_or(Wrong::malformed())?)?;
        }
        match self.call_result(Value::Rigid(rigid), &telescope) {
            Ok(result) => Ok(Some(result)),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
            Err(Refusal::Stuck(_)) => Ok(None),
        }
    }

    /// The type a `match` takes a value that waits at: its type, where
    /// an `Array(T, n)` is the list of its cells, `List(Content(T))`
    /// (`language/memory.md`, Arrays), as the `match` on a list it is
    /// given to reads it. Every reader of the constructors of what a
    /// `match` waits on asks it. None where the type is not found.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides type_of_waiting): the one answer: the type a match takes what it waits on at
    pub fn matched_type(&mut self, waiting: Value) -> Answer<Option<Value>> {
        let Some(type_) = self.type_of_waiting(waiting)? else {
            return Ok(None);
        };
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(Some(type_));
        };
        let (
            Some(Known::Former {
                cells: Some([list, content]),
                ..
            }),
            Some(given),
        ) = (self.known_name(node.global()), node.arguments())
        else {
            return Ok(Some(type_));
        };
        let held = self
            .state()
            .region()
            .argument(given, 0)
            .ok_or(Wrong::malformed())?;
        if let Some(content) = self.library_applied(
            luminus_work::stated::StatedRow::Alone(Known::Content),
            Known::Content,
            &[held],
        )? && let Some(cells) = self.library_applied(
            luminus_work::stated::StatedRow::Alone(Known::List),
            Known::List,
            &[content],
        )? {
            return Ok(Some(cells));
        }
        let reading = node.mention().reading();
        let content = self.companion(node.global(), content)?;
        let content = self.known_value(content, reading)?;
        let list = self.companion(node.global(), list)?;
        let list = self.known_value(list, reading)?;
        let content = self.applied_to(content, &[held])?;
        Ok(Some(self.applied_to(list, &[content])?))
    }

    /// A value applied to values, as evaluation applies it. O(the values)
    /// beside what the application computes.
    ///
    /// # Errors
    ///
    /// What applying it refuses.
    pub(crate) fn applied_to(&mut self, function: Value, values: &[Value]) -> Result<Value, Wrong> {
        if values.is_empty() {
            return Ok(function);
        }
        let given = self.state_mut().values().reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.state_mut()
                .values()
                .give(given, position as u32, *value);
        }
        Ok(self.evaluating(|machine, work| machine.applied(work, function, given))?)
    }

    /// The head of a family of types: a function opened under a new
    /// variable of each of its binders, to the weak head of its body,
    /// again while that is a function; any other value at its weak head.
    /// So a trait at `function (part: Part) { Access(at, content, part =
    /// part) }` is at the former `Access` (`luminus_checker_asking`,
    /// `instances.rs`, `slot_of`). O(the binders) beside the evaluation.
    ///
    /// # Errors
    ///
    /// What evaluating the body refuses.
    pub fn family_head(&mut self, value: Value) -> Result<Value, Wrong> {
        // The head of a family as it stands, which the table reads a
        // slot by: a head not known yet is no slot (`slot_of`).
        let mut value = self.weak_head(value)?;
        while let Some((_, body)) = self.opened_function_read(value.as_it_stands())? {
            value = self.weak_head(body)?;
        }
        Ok(value)
    }

    /// A function opened: a new variable for each of its binders, of its
    /// type, and its body at them. None where the value is no function;
    /// the wait where its head is not known yet. O(its binders).
    ///
    /// # Errors
    ///
    /// The wait, and what evaluating the binders refuses.
    pub(crate) fn opened_function(
        &mut self,
        value: Value,
    ) -> luminus_work::run::Rule<Option<(Vec<Local>, Value)>> {
        let settled = self.settled_head(value)?;
        Ok(self.opened_function_read(settled)?)
    }

    /// A head read opened as a function (`opened_function`): of a
    /// `Settled` head, or of a value read as it stands by a reader that
    /// says so.
    pub(crate) fn opened_function_read(
        &mut self,
        head: impl Into<crate::value::AsItStands>,
    ) -> Result<Option<(Vec<Local>, Value)>, Wrong> {
        let Some(closure) = head.into().function() else {
            return Ok(None);
        };
        let closure = self.state().region()[closure];
        let (_, count, Some(body)) = self.state().shape(self.work(), closure)? else {
            return Err(Wrong::malformed());
        };
        let frame = self
            .state_mut()
            .values()
            .frame(closure.environment(), count);
        let mut locals = Vec::with_capacity(count);
        for position in 0..count {
            let binder = self.state().binder(self.work(), closure, position)?;
            let type_ = self.evaluating(|machine, work| {
                machine.evaluate(
                    work,
                    closure.instance(),
                    binder.type_,
                    Environment::of(closure.environment(), frame, position as u32),
                )
            })?;
            let local = self.state_mut().values().local(type_);
            self.state_mut()
                .values()
                .give_in_frame(frame, position as u32, local);
            locals.push(local);
        }
        let body = self.evaluating(|machine, work| {
            machine.evaluate(
                work,
                closure.instance(),
                body,
                Environment::of(closure.environment(), frame, count as u32),
            )
        })?;
        Ok(Some((locals, body)))
    }

    /// The type of a value that waits: a variable, a neutral, whose head
    /// may be an unknown read where it was made, or what a declared
    /// member gives; none where it is not found. An unknown
    /// solved is read through, so the answer is the same whether or not
    /// a collection has written its solution in its place.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides spine_step): the type each node of a waiting value is taken at
    // tidy(decides type_of_waiting): its definition
    pub fn type_of_waiting(&mut self, waiting: Value) -> Answer<Option<Value>> {
        let waiting = self.evaluating(|machine, work| machine.force(work, waiting))?;
        let neutral = match waiting {
            Value::Local(local) => return Ok(Some(self.state().region()[local].type_())),
            Value::Neutral(neutral) => neutral,
            // What a declared member gives, with no elimination after it.
            Value::Rigid(rigid)
                if {
                    let global = self.state().region()[rigid].global();
                    self.evaluating(|machine, work| machine.has_no_body(work, global))
                } =>
            {
                return self.member_gives(rigid);
            }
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
            | Value::Literal(_) => return Ok(None),
        };
        // The eliminations from the neutral in to its head, or to one
        // whose type is kept. The type of each rests on what was read
        // for those below it.
        let start = self.reading_starts();
        let mut pending = Vec::new();
        let mut at = Some(neutral);
        let mut type_ = None;
        while let Some(neutral) = at {
            if self.limits().tuning.shortcuts.neutral_types
                && let Some(kept) = {
                    let (memos, work) = self.memos_and_writer();
                    memos
                        .neutral_types
                        .get(neutral, |unknown| work.solution(unknown).is_none())
                }
            {
                type_ = Some(self.state_mut().values().answer(kept));
                break;
            }
            pending.push(neutral);
            at = self.state().region()[neutral].of();
        }
        while let Some(neutral) = pending.pop() {
            let node = self.state().region()[neutral];
            let (before, eliminated) = match (type_, node.of()) {
                (Some(type_), Some(of)) => (type_, Value::Neutral(of)),
                _ => match node.head() {
                    Head::Local(local) => {
                        (self.state().region()[local].type_(), Value::Local(local))
                    }
                    Head::Definition(mention) => (
                        self.evaluating(|machine, work| machine.declared_type(work, mention))?,
                        Value::Neutral(neutral),
                    ),
                    Head::Cast(cast) => (self.state().region()[cast].to(), Value::Neutral(neutral)),
                    // What a declared member gives at its arguments.
                    Head::Member(rigid) => {
                        let Some(gives) = self.member_gives(rigid)? else {
                            return Ok(None);
                        };
                        (gives, Value::Rigid(rigid))
                    }
                    Head::Join(sequence, cursor) => {
                        let node = self.state().region()[sequence];
                        let type_ = self.evaluating(|machine, work| {
                            machine
                                .join_statement(work, node, cursor)
                                .map(|(type_, _, _)| type_)
                        })?;
                        let type_ = self.evaluating(|machine, work| {
                            machine.evaluate(work, node.instance(), type_, node.environment())
                        })?;
                        (type_, Value::Neutral(neutral))
                    }
                    // A decided hole is of its goal.
                    Head::Decided(closure) => {
                        let node = self.state().region()[closure];
                        let Some((goal, _, _)) = self
                            .state()
                            .form(self.work(), node.instance(), node.term())
                            .decided()
                        else {
                            return Err(Wrong::malformed());
                        };
                        let type_ = self.evaluating(|machine, work| {
                            machine.evaluate(work, node.instance(), goal, node.environment())
                        })?;
                        (type_, Value::Neutral(neutral))
                    }
                    // A move, and an array that repeats an item a count
                    // that is no closed number, is of the type its term
                    // states.
                    Head::Unopened(closure) => {
                        let node = self.state().region()[closure];
                        let stated =
                            match self.state().form(self.work(), node.instance(), node.term()) {
                                luminus_terms::Form::Primitive {
                                    type_,
                                    primitive:
                                        luminus_terms::Primitive::Cut { .. }
                                        | luminus_terms::Primitive::CutThrough { .. }
                                        | luminus_terms::Primitive::Mend { .. }
                                        | luminus_terms::Primitive::MendThrough { .. }
                                        | luminus_terms::Primitive::RepeatedArray { .. },
                                } => type_,
                                luminus_terms::Form::Variable(_)
                                | luminus_terms::Form::Mention(..)
                                | luminus_terms::Form::Sort(..)
                                | luminus_terms::Form::FunctionType { .. }
                                | luminus_terms::Form::Function { .. }
                                | luminus_terms::Form::Application { .. }
                                | luminus_terms::Form::Sequence { .. }
                                | luminus_terms::Form::Match(..)
                                | luminus_terms::Form::TupleType { .. }
                                | luminus_terms::Form::Tuple { .. }
                                | luminus_terms::Form::Projection { .. }
                                | luminus_terms::Form::Primitive { .. }
                                | luminus_terms::Form::Cast { .. }
                                | luminus_terms::Form::Decided { .. }
                                | luminus_terms::Form::Ap { .. }
                                | luminus_terms::Form::Number { .. }
                                | luminus_terms::Form::Offset { .. }
                                | luminus_terms::Form::List { .. }
                                | luminus_terms::Form::Unknown { .. } => {
                                    return Err(Wrong::malformed());
                                }
                            };
                        let type_ = self.evaluating(|machine, work| {
                            machine.evaluate(work, node.instance(), stated, node.environment())
                        })?;
                        (type_, Value::Neutral(neutral))
                    }
                    // An unknown read where it was made is of the type it
                    // was made at, whatever it comes to: so is each
                    // elimination of it, as `A.Owned` of an allocator `A`
                    // not found yet.
                    Head::Unknown(flexible) => {
                        let node = self.state().region()[flexible];
                        let unknown = node.unknown();
                        match self.entries().type_of(unknown) {
                            Some(type_)
                                if self.entries().environment(unknown)
                                    == Some(node.environment()) =>
                            {
                                (type_, Value::Unknown(flexible))
                            }
                            _ => return Ok(None),
                        }
                    }
                    Head::Ap(_) => return Ok(None),
                },
            };
            let after = match node.elimination() {
                None => before,
                Some(Elimination::Apply(arguments)) => {
                    let Some(closure) = self.weak_head(before)?.as_it_stands().function_type()
                    else {
                        return Ok(None);
                    };
                    let mut telescope = self.telescope_of(closure)?;
                    for position in 0..arguments.count() {
                        let argument = self.state().region().argument(arguments, position);
                        self.give(&mut telescope, argument.ok_or(Wrong::malformed())?)?;
                    }
                    match self.call_result(eliminated, &telescope) {
                        Ok(result) => result,
                        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                            return Err(wrong);
                        }
                        Err(Refusal::Stuck(_)) => return Ok(None),
                    }
                }
                Some(Elimination::Case(closure, cursor)) => {
                    let node = self.state().region()[closure];
                    self.evaluating(|machine, work| {
                        let motive = machine.case_at(work, node, cursor)?.motive();
                        machine.enter_branch(work, node, motive, &[eliminated])
                    })?
                }
                Some(Elimination::Address(type_, _)) => {
                    let node = self.state().region()[type_];
                    self.evaluating(|machine, work| {
                        machine.evaluate(work, node.instance(), node.term(), node.environment())
                    })?
                }
                // Read through the constructor the value is at, or the one
                // its type leaves, as the rule of a field reads it
                // (`record_by_constructor`): a field of a value of a `type`
                // with an index is of a type too.
                Some(Elimination::Project(field)) => {
                    let record = match self.record_by_constructor(before, Some(eliminated)) {
                        Ok(record) => record.map(|(record, _)| record),
                        Err(Refusal::Stuck(_)) => None,
                        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                            return Err(wrong);
                        }
                    };
                    let Some(record) = record else {
                        return Ok(None);
                    };
                    let fields = record.fields();
                    let (Some(mut telescope), true) = (record.telescope, field < fields) else {
                        return Ok(None);
                    };
                    for earlier in 0..field {
                        let projected = self.evaluating(|machine, work| {
                            machine.project(work, eliminated, earlier)
                        })?;
                        self.give(&mut telescope, projected)?;
                    }
                    self.parameter(&telescope)?
                }
            };
            let reads = self.reads_since(start);
            self.conversion_memos
                .neutral_types
                .keep(neutral, after, reads);
            type_ = Some(after);
        }
        Ok(type_)
    }

    /// The answer, holding no pair beside a difference where the two
    /// compared are not of one shape.
    fn nothing_beside<A: Difference>(answer: Conversion<A>, shaped: bool) -> Conversion<A> {
        match answer {
            Conversion::Apart(apart) if !shaped => Conversion::Apart(apart.holding(None)),
            answer @ (Conversion::Equal | Conversion::Apart(_) | Conversion::Blocked(_)) => answer,
        }
    }

    fn argument_pair(
        &self,
        left: Arguments,
        right: Arguments,
        position: u32,
    ) -> Answer<[Value; 2]> {
        let value = |arguments: Arguments| {
            self.state()
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())
        };
        Ok([value(left)?, value(right)?])
    }

    /// A question a comparison asks that answers yes or no, or waits on
    /// an unknown, as its answer: the pair of the turn blocked there.
    pub(crate) fn answer_of<A: Difference>(
        &mut self,
        answered: Result<bool, luminus_work::run::Refusal>,
    ) -> Answer<Conversion<A>> {
        match answered {
            Ok(one) => Ok(self.equal_if(one)),
            Err(luminus_work::run::Refusal::Stuck(unknown)) => self.blocked_on(unknown),
            Err(
                luminus_work::run::Refusal::Wrong(wrong)
                | luminus_work::run::Refusal::Differs(wrong, _),
            ) => Err(wrong),
        }
    }

    /// Whether two kinds, each found or waited for, are one.
    pub(crate) fn kinds_one<A: Difference>(
        &mut self,
        left: Result<luminus_terms::Kind, luminus_work::run::Refusal>,
        right: Result<luminus_terms::Kind, luminus_work::run::Refusal>,
    ) -> Answer<Conversion<A>> {
        match (left, right) {
            (
                Err(
                    luminus_work::run::Refusal::Wrong(wrong)
                    | luminus_work::run::Refusal::Differs(wrong, _),
                ),
                _,
            )
            | (
                _,
                Err(
                    luminus_work::run::Refusal::Wrong(wrong)
                    | luminus_work::run::Refusal::Differs(wrong, _),
                ),
            ) => Err(wrong),
            (Err(luminus_work::run::Refusal::Stuck(unknown)), _)
            | (_, Err(luminus_work::run::Refusal::Stuck(unknown))) => self.blocked_on(unknown),
            (Ok(left), Ok(right)) if left == right => Ok(Conversion::Equal),
            (Ok(_), Ok(_)) => Ok(self.different()),
        }
    }
}
