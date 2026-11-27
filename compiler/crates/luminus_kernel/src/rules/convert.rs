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
//! begins and one comparison where a difference is made; the kernel's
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
//!    on with the other pairs, so one that is apart decides.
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
//! Time: the nodes of the two values it reads, each pair of values with a
//! node once in a check, and for two values that wait the steps of their
//! heads and one elimination for each level of their spines
//! (`opened_side`, `Region::stuck`). Space: one entry for each such pair found equal.
//! Comparing the last arguments of two calls goes on in a loop, so two long
//! chains of constructors cost no nesting.
//!
//! A definition whose body is not written yet does not open: two calls of
//! it are compared by their arguments, and it differs from anything else.
//! Asked at last (`Check::at_last`), as an elaborator asks when a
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
//! Two proofs of one proposition convert, and two tokens of one type.
//! After the test of one value and before anything is opened, two values
//! that are both known to be such are equal (`single`): a variable by
//! the class of its type, which is kept; what a member stated to give a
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
//! proof is what rule 4 allows (`proposition.rs`). Cost: O(1) for each
//! pair of proofs, whatever their size.
//!
//! **Two `match`es that wait** are one where the values they wait on
//! convert and they agree on what their term reads of its environment,
//! a variable read only through fields at those fields (`reads.rs`); two
//! of two terms where their motives and branches are one under the same
//! new variables. A `match` on a proof is its branch once its indices
//! convert (`proposition.rs`).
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

use luminus_terms::Read as _;
use luminus_terms::{Declaration, Kinded, Known, OneKind, Polarity, Term};

use crate::rules::arithmetic::Cancelled;
use crate::rules::check::Check;
use crate::rules::evaluate::Arm;
use crate::rules::run::{Conversion, Part, Refusal, Run, Wrong};
use crate::rules::spine::{DefinitionCalled, Spine, Stepped};
use crate::rules::undecided::{Beside, Blocked, Difference, Side, Undecided};
use crate::rules::walk::{Asked, Kept, Part as WalkPart, Property, Shape};

use crate::rules::value::{
    Arguments, Closure, Elimination, Environment, Global, Head, LiteralNode, Neutral, Value,
};

/// That two values differ whatever is solved later: only
/// `Check::different_since` makes one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct No {
    made: (),
}

/// What a reading rested on that may change (`Check::rests_on`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RestsOn<U> {
    /// It read what a refinement in force gave.
    pub refined: bool,
    /// An unknown it met where it needed its value, not solved yet: its
    /// answer may change once the unknown is.
    pub unknown: Option<U>,
}

/// A mark of what a comparison that is tried keeps (`trial`): the facts
/// about levels, the pairs found equal and the unknowns met.
#[derive(Clone, Copy)]
struct Trial {
    facts: Option<crate::rules::facts::FactsMark>,
    pairs: crate::rules::answers::AnswersMark,
    met: usize,
}

/// The turn of conversion in work (`compare_pairs`): its reading, its
/// pair and whether the left side is to fit the right, and whether it
/// compares as written, where a difference only says that the two are not
/// shown one.
#[derive(Clone, Copy)]
pub(crate) struct Comparing<U> {
    start: crate::rules::value::ReadingStart,
    as_written: bool,
    left: Value<U>,
    right: Value<U>,
    fit: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    /// Definitions are opened as needed, and two calls of one definition
    /// are first tried as written.
    Lazy,
    /// Nothing is opened and no unknown solved: equal, or not shown.
    AsWritten,
    /// Every definition is opened.
    Opened,
}

/// What comparing one pair comes to.
enum Next<U, A = No> {
    Answer(Conversion<U, A>),
    /// The answer is that of another pair, with `before` holding too.
    /// `keeps` says the pair is the one asked, opened: it is compared in
    /// the direction the first was.
    Pair {
        before: Conversion<U, A>,
        left: Value<U>,
        right: Value<U>,
        mode: Mode,
        keeps: bool,
    },
}

type Answer<T> = Result<T, Wrong>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether two values convert: equal, apart, or blocked on what it
    /// could not decide, which no one is asked to solve: the asker goes on
    /// from the pairs.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn conversion(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        self.compare(left, right, Mode::Lazy)
    }

    /// Whether two values convert as they stand: an unknown one of them
    /// meets is not solved, and the two are then not known to be one.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn converts_as_it_stands(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        Ok(self.atoms_compared(left, right)?.is_equal())
    }

    /// Whether two values convert as they stand with their levels aside:
    /// whether they are one shape, as the sides of an equation are read,
    /// which is at every level (`Check::levels_aside`).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn converts_levels_aside(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        self.levels_aside(|check| check.converts_as_it_stands(left, right))
    }

    /// How two atoms of a reading compare as they stand, solving
    /// nothing: equal, different, or waiting on an unknown
    /// (`reading.rs`).
    pub(crate) fn atoms_compared(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        let trial = self.trial();
        let answer = self.compare(left, right, Mode::Lazy);
        if !matches!(answer, Ok(Conversion::Equal)) {
            self.give_up(trial);
        }
        answer
    }

    /// Whether a value is an occurrence of another, for a type written
    /// over the other: the two convert as they stand, and the value is a
    /// variable or waits, what a member with no body gives included, and
    /// is no value of a type of one value.
    /// Conversion takes such a value as equal to any value of its type,
    /// so it would occur wherever a value of its type stands.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn occurs_as(
        &mut self,
        value: Value<R::Unknown>,
        of: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        let forced = self.force(value)?;
        let waits = match forced {
            Value::Neutral(_) | Value::Local(_) => true,
            Value::Rigid(rigid) => {
                let global = self.state.region.rigids[rigid.0].global();
                self.state.has_no_body(&self.work, global)
            }
            _ => false,
        };
        if !waits || self.single(forced)? {
            return Ok(false);
        }
        self.converts_as_it_stands(forced, of)
    }

    /// Whether a type found fits a type expected: the two convert, but
    /// that a sort of the first is at a level at most that of the other,
    /// a function type fits by its result, and a `type` by its covariant
    /// levels (`language/theory.md`, Universes).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn conversion_fit(
        &mut self,
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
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
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
    ) -> Result<Option<Blocked<R::Unknown>>, Wrong> {
        let trial = self.trial();
        let answer: Conversion<R::Unknown, Beside<R::Unknown>> =
            self.compare_towards(found, expected, Mode::Lazy, true)?;
        if !answer.is_equal() {
            self.give_up(trial);
        }
        Ok(match answer {
            Conversion::Equal => None,
            Conversion::Blocked(blocked) => Some(blocked),
            Conversion::Apart(apart) => apart.beside(),
        })
    }

    fn compare<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        self.compare_towards(left, right, mode, false)
    }

    /// Whether two values are one as they are written, with nothing
    /// opened and no unknown solved.
    pub(crate) fn as_written(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Answer<Conversion<R::Unknown>> {
        self.compare(left, right, Mode::AsWritten)
    }

    /// Whether two types are one as written, their levels aside: what a
    /// comparison tried keeps goes where it does not show them one.
    pub(crate) fn one_shape_as_written(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Answer<bool> {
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
    fn compare_towards<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<R::Unknown, A>> {
        // The turns of this comparison read from their own starts; the
        // turn that asked it goes on reading from its own once it ends.
        let outer = self.comparing;
        let answer = self.nested(|check| check.compare_pairs(left, right, mode, fit));
        self.comparing = outer;
        answer
    }

    /// What a reading that began at `start` rested on that may change:
    /// whether it read what a refinement gave, and an unknown it met
    /// unsolved that is still not solved. O(1) where it met none.
    pub fn rests_on(&self, start: crate::rules::value::ReadingStart) -> RestsOn<R::Unknown> {
        RestsOn {
            refined: self.state.region.read_refined_since(start),
            unknown: self.met_unsolved(start, None),
        }
    }

    /// The deepest refinement in force a reading that began at `start`
    /// read: what it found holds wherever that one is in force.
    pub fn read_under(
        &self,
        start: crate::rules::value::ReadingStart,
    ) -> crate::rules::value::ReadUnder<R::Unknown> {
        self.state.region.read_under(start)
    }

    /// The first unknown a reading that began at `start` met unsolved,
    /// other than `other_than`, that is still not solved: what its
    /// answer waits on. O(1) where it met none.
    pub fn met_unsolved(
        &self,
        start: crate::rules::value::ReadingStart,
        other_than: Option<R::Unknown>,
    ) -> Option<R::Unknown> {
        self.state
            .region
            .met_since(start)
            .iter()
            .copied()
            .find(|&unknown| Some(unknown) != other_than && self.work.solution(unknown).is_none())
    }

    /// Where a reading begins, for `rests_on` and `different_since`.
    pub fn reading_starts(&mut self) -> crate::rules::value::ReadingStart {
        self.state.region.reading_starts()
    }

    /// What a reading that began at `start` read that may change, for an
    /// answer to be kept with (`answers.rs`).
    pub(crate) fn reads_since(
        &self,
        start: crate::rules::value::ReadingStart,
    ) -> Option<crate::rules::answers::Reads<R::Unknown>> {
        self.state.reads_since(&self.work, start)
    }

    /// Forgets the unknowns met and the refinements read so far: no
    /// reading is open, as at the head of a statement or a stage of
    /// whoever drives the rules.
    pub fn forget_met(&mut self) {
        self.state.region.forget_met();
    }

    /// Keeps of the unknowns met those `keep` answers for: an attempt
    /// given up drops those it made, and keeps what its answer rests on.
    pub fn keep_met(&mut self, keep: impl Fn(R::Unknown) -> bool) {
        self.state.region.keep_met(keep);
    }

    /// That two values differ, as the turn of conversion in work found:
    /// stuck where that turn met an unknown not solved yet, and in a
    /// turn that compares as written, which only says that the two are
    /// not shown one, different.
    pub(crate) fn different<A: Difference<R::Unknown>>(&mut self) -> Conversion<R::Unknown, A> {
        self.different_after(self.comparing.filter(|turn| !turn.as_written))
    }

    /// That two values differ, as a reading that began at `start` found:
    /// blocked where it met an unknown not solved yet, on the pair that
    /// was read.
    pub fn different_since(
        &mut self,
        start: crate::rules::value::ReadingStart,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Conversion<R::Unknown> {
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
    fn different_after<A: Difference<R::Unknown>>(
        &mut self,
        read: Option<Comparing<R::Unknown>>,
    ) -> Conversion<R::Unknown, A> {
        match read.and_then(|read| Some((read, self.rests_on(read.start).unknown?))) {
            Some((read, unknown)) => self.blocked(Undecided::new(
                read.left,
                read.right,
                unknown,
                None,
                read.fit,
                self.state.levels_aside > 0,
            )),
            None => Conversion::Apart(A::made(No { made: () })),
        }
    }

    /// The pair of the turn in work, blocked on `unknown`, which a part of
    /// its comparison waits on.
    fn blocked_on<A: Difference<R::Unknown>>(
        &mut self,
        unknown: R::Unknown,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let Some(turn) = self.comparing else {
            return Err(Wrong::Malformed);
        };
        Ok(self.blocked(Undecided::new(
            turn.left,
            turn.right,
            unknown,
            None,
            turn.fit,
            self.state.levels_aside > 0,
        )))
    }

    /// A mark of what a comparison that is tried keeps: the facts about
    /// levels and the pairs found equal.
    fn trial(&mut self) -> Trial {
        Trial {
            facts: self.kept().map(|kept| kept.mark()),
            pairs: self.state.region.pairs.mark(),
            met: self.state.region.met_length(),
        }
    }

    /// Gives up what a comparison kept since a mark.
    fn give_up(&mut self, trial: Trial) {
        if let (Some(kept), Some(facts)) = (self.kept(), trial.facts) {
            kept.back(facts);
        }
        self.state.region.pairs.truncate(trial.pairs);
    }

    /// Gives up a comparison tried first, whose answer is not the one
    /// given: what it kept, and what it read, which no answer rests on,
    /// since the answer comes of what is compared after it.
    fn passed_over(&mut self, trial: Trial) {
        self.give_up(trial);
        self.state.region.unmet(trial.met);
    }

    fn compare_pairs<A: Difference<R::Unknown>>(
        &mut self,
        mut left: Value<R::Unknown>,
        mut right: Value<R::Unknown>,
        mut mode: Mode,
        mut fit: bool,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let mut answer = Conversion::Equal;
        // The pair asked, as it was first found, and where the reading of
        // its answer began: every turn after reads from there on.
        let mut first = None;
        let start = self.state.region.reading_starts();
        let steps = self.state.steps;
        // A pair compared with its levels aside says nothing of levels.
        let keeps_pairs = self.state.levels_aside == 0;
        // The arithmetic is asked of the first pair with a head it
        // reads, and not again of the pairs that come of it.
        let mut linear_asked = false;
        loop {
            // Each turn is a reading of its own: a difference found in
            // it rests on what it read (`different`).
            self.comparing = Some(Comparing {
                start: self.state.region.reading_starts(),
                as_written: mode == Mode::AsWritten,
                left,
                right,
                fit,
            });
            self.state.step()?;
            left = self.state.force(&self.work, left)?;
            right = self.state.force(&self.work, right)?;
            if left == right {
                break;
            }
            // Two proofs of one proposition, or two tokens, before either
            // is opened.
            if self.state.shortcuts.single {
                // It only ends the turn: where it does not, what it read
                // is no part of the answer.
                let met = self.state.region.met_length();
                if self.single(left)? && self.single(right)? {
                    break;
                }
                self.state.region.unmet(met);
            }
            // A pair blocked on an unknown holds the other side as found,
            // which whoever solves it solves it with: a call stays the call.
            if mode == Mode::Opened
                && self.state.flexible(left).is_none()
                && self.state.flexible(right).is_none()
            {
                left = self.weak_head(left)?;
                right = self.weak_head(right)?;
                if left == right {
                    break;
                }
            }
            let pair = (left, right, fit);
            let kept = left.has_node() && right.has_node();
            if kept
                && self.state.shortcuts.pairs
                && let Some(kept) = self
                    .state
                    .region
                    .pairs
                    .get(pair, |unknown| self.work.solution(unknown).is_none())
            {
                self.state.region.answer(kept);
                break;
            }
            if kept && keeps_pairs && first.is_none() {
                first = Some(pair);
            }
            if !linear_asked && (self.is_arithmetic(left) || self.is_arithmetic(right)) {
                linear_asked = true;
                // It only accepts: where it does not, what it read is no
                // part of the answer the turn goes on to find.
                let met = self.state.region.met_length();
                if self.linear_one(left, right, mode != Mode::AsWritten)? == Some(true) {
                    break;
                }
                self.state.region.unmet(met);
            }
            match self.compare_heads(left, right, mode, fit)? {
                Next::Answer(found) => {
                    answer = self.and(answer, found);
                    break;
                }
                Next::Pair {
                    before,
                    left: next_left,
                    right: next_right,
                    mode: next_mode,
                    keeps,
                } => {
                    answer = self.and(answer, before);
                    (left, right, mode) = (next_left, next_right, next_mode);
                    fit = fit && keeps;
                }
            }
        }
        // A pair decided in its own turn, with nothing nested and nothing
        // opened, is decided again for what a lookup costs: it is not
        // kept. Each turn is a step.
        let went_past_its_turn = steps.saturating_sub(self.state.steps) > 1;
        if let (Conversion::Equal, Some(pair)) = (&answer, first)
            && went_past_its_turn
        {
            let reads = self.reads_since(start);
            self.state.region.pairs.keep(pair, (), reads);
        }
        Ok(answer)
    }

    /// An `Array(T, n)` against a `List` of `Content(T)`, where the
    /// first is to fit the second (`language/memory.md`, Arrays): the
    /// pair of the two element types, or the `Content(T)` a run that
    /// has unknowns writes where the list is of an unknown. None where
    /// the two are no such pair.
    fn array_as_cells<A: Difference<R::Unknown>>(
        &mut self,
        array: crate::rules::value::RigidNode,
        list: crate::rules::value::RigidNode,
        mode: Mode,
    ) -> Answer<Option<Next<R::Unknown, A>>> {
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
        let (Some(array_given), Some(list_given)) = (array.arguments, list.arguments) else {
            return Ok(None);
        };
        if array_given.count != 2 || list_given.count != 1 {
            return Ok(None);
        }
        let held = self
            .state
            .region
            .value(array_given.start)
            .ok_or(Wrong::Malformed)?;
        let of = self
            .state
            .region
            .value(list_given.start)
            .ok_or(Wrong::Malformed)?;
        let of = self.state.force(&self.work, of)?;
        let content = if self.state.flexible(of).is_some() {
            match self.library_applied(
                crate::rules::stated::StatedRow::Content,
                Known::Content,
                &[held],
            )? {
                Some(content) => content,
                None => return Ok(None),
            }
        } else {
            match self.known_applied(of)? {
                Some((Known::Content, given)) if given.len() == 1 => {
                    return Ok(Some(Next::Pair {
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
        Ok(Some(Next::Pair {
            before: Conversion::Equal,
            left: content,
            right: of,
            mode,
            keeps: false,
        }))
    }

    fn compare_heads<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
        fit: bool,
    ) -> Answer<Next<R::Unknown, A>> {
        let headed = match (self.state.flexible(left), self.state.flexible(right)) {
            (Some(unknown), _) => Some((unknown, Side::Left)),
            (None, Some(unknown)) => Some((unknown, Side::Right)),
            (None, None) => None,
        };
        if let Some((unknown, side)) = headed {
            if mode == Mode::AsWritten {
                return Ok(Next::Answer(self.different()));
            }
            return Ok(Next::Answer(self.blocked(Undecided::new(
                left,
                right,
                unknown,
                Some(side),
                fit,
                self.state.levels_aside > 0,
            ))));
        }
        // A held call whose arguments wait on an unknown, against a number,
        // where it is an atom until they are closed: it waits on the
        // unknown, as a call stuck on one does.
        if mode != Mode::AsWritten {
            let met = self.state.region.met_length();
            if let Some(unknown) = self.held_against_number(left, right)? {
                return Ok(Next::Answer(self.blocked_on(unknown)?));
            }
            // Where it answers none, what it read is no part of the answer.
            self.state.region.unmet(met);
        }
        // What a member with no body gives is read by a rule on it.
        if mode != Mode::AsWritten {
            let read_left = self.declared_call_read(left)?;
            let read_right = self.declared_call_read(right)?;
            if read_left.is_some() || read_right.is_some() {
                return Ok(Next::Pair {
                    before: Conversion::Equal,
                    left: read_left.unwrap_or(left),
                    right: read_right.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
        }
        if mode != Mode::AsWritten
            && let Some(next) = self.compare_literals(left, right, mode)?
        {
            return Ok(next);
        }
        let waits = |value| matches!(value, Value::Local(_) | Value::Neutral(_));
        match (waits(left), waits(right)) {
            (true, true) => return self.compare_waiting(left, right, mode, fit),
            (true, false) => return self.compare_with_waiting(left, right, mode, false),
            (false, true) => return self.compare_with_waiting(right, left, mode, true),
            (false, false) => {}
        }
        if mode != Mode::AsWritten
            && let Some(answer) = self.compare_equalities(left, right, mode)?
        {
            return Ok(Next::Answer(answer));
        }
        let answer = match (left, right) {
            (Value::Sort(left, left_level), Value::Sort(right, right_level)) => {
                let levels = if fit {
                    self.levels_at_most(left_level, 0, right_level)?
                } else {
                    self.levels_equal(left_level, right_level)?
                };
                self.equal_if(left == right && levels)
            }
            (Value::FunctionType(left), Value::FunctionType(right)) => {
                self.compare_binders(left, right, mode, fit)?
            }
            // A row type against a function type, or another row type:
            // binder by binder, then the two results.
            (Value::Over(_), _) | (_, Value::Over(_)) => {
                match (self.binders_of(left)?, self.binders_of(right)?) {
                    (Some(one), Some(other)) => {
                        let mut compare =
                            |check: &mut Self, one, other| check.compare(one, other, mode);
                        self.telescopes_one(one, other, true, &mut compare)?
                    }
                    _ => self.different(),
                }
            }
            (Value::TupleType(left), Value::TupleType(right)) => {
                self.compare_binders(left, right, mode, false)?
            }
            (Value::Function(left), Value::Function(right)) => {
                self.compare_functions(left, right, mode)?
            }
            (Value::Rigid(left), Value::Rigid(right)) => {
                let (left, right) = (
                    self.state.region.rigids[left.0],
                    self.state.region.rigids[right.0],
                );
                if !self.state.same_global(left.global(), right.global()) {
                    // An array is the list of its cells: it fits a list
                    // of the contents of its element.
                    if fit {
                        let met = self.state.region.met_length();
                        if let Some(next) = self.array_as_cells(left, right, mode)? {
                            return Ok(next);
                        }
                        self.state.region.unmet(met);
                    }
                    return Ok(Next::Answer(self.different()));
                }
                let (Some(left_given), Some(right_given)) = (left.arguments, right.arguments)
                else {
                    let bare = left.arguments.is_none() && right.arguments.is_none();
                    let one = bare && self.rigids_one(left, right, fit)?;
                    return Ok(Next::Answer(self.equal_if(one)));
                };
                // The arguments first: two mentions are one where their
                // arguments are. Where the mentions read one instance
                // nothing is asked, and the last pair is left to the loop.
                let (left_at, right_at) = (left.mention.reading(), right.mention.reading());
                let skipped = self.skipped_positions(left.global(), left_given.count)?;
                if left_at == right_at {
                    return self.compare_calls(left_given, right_given, mode, skipped);
                }
                let trial = self.trial();
                let mut answer = self.compare_arguments(
                    left_given,
                    right_given,
                    left_given.count,
                    mode,
                    skipped,
                )?;
                // The two mentions are one beside their arguments: where
                // those are blocked, the answer is once they are solved.
                if !answer.differs() && !self.rigids_one(left, right, fit)? {
                    answer = self.different();
                }
                if answer.differs() {
                    self.give_up(trial);
                }
                answer
            }
            (Value::Tuple(left), Value::Tuple(right)) => {
                let (left, right) = (
                    self.state.region.tuples[left.0].fields,
                    self.state.region.tuples[right.0].fields,
                );
                return self.compare_calls(left, right, mode, None);
            }
            _ => self.different(),
        };
        Ok(Next::Answer(answer))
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
    fn compare_literals<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Option<Next<R::Unknown, A>>> {
        let node = |check: &Self, value| match value {
            Value::Literal(literal) => Some(check.state.region.literals[literal.0]),
            _ => None,
        };
        let pair = |left, right| Next::Pair {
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
                        && *self.state.region.words(left_magnitude)
                            == *self.state.region.words(right_magnitude);
                    Some(Next::Answer(self.equal_if(same)))
                }
                (
                    Some(LiteralNode::List {
                        items: left_items,
                        repeated: None,
                        ..
                    }),
                    Some(LiteralNode::List {
                        items: right_items,
                        repeated: None,
                        ..
                    }),
                ) => Some(if left_items.count == right_items.count {
                    self.compare_calls(left_items, right_items, mode, None)?
                } else {
                    Next::Answer(self.different())
                }),
                // One item repeated as many times on each side is that
                // item on each side; any other pair with a repeat is
                // compared a copy at a time.
                (
                    Some(LiteralNode::List {
                        items: left_items,
                        repeated: Some(left_count),
                        ..
                    }),
                    Some(LiteralNode::List {
                        items: right_items,
                        repeated: Some(right_count),
                        ..
                    }),
                ) if *self.state.region.words(left_count)
                    == *self.state.region.words(right_count) =>
                {
                    Some(self.compare_calls(left_items, right_items, mode, None)?)
                }
                (Some(LiteralNode::List { .. }), Some(LiteralNode::List { .. })) => Some(pair(
                    self.state.constructor_form(&self.work, left)?,
                    self.state.constructor_form(&self.work, right)?,
                )),
                (Some(LiteralNode::List { .. }), None) if matches!(right, Value::Rigid(_)) => {
                    Some(pair(self.state.constructor_form(&self.work, left)?, right))
                }
                (None, Some(LiteralNode::List { .. })) if matches!(left, Value::Rigid(_)) => {
                    Some(pair(left, self.state.constructor_form(&self.work, right)?))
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
            return Ok(Some(Next::Answer(self.different())));
        };
        // A value that waits against a number above it, with nothing
        // dropped and no unknown to solve, is another value.
        let waits = |check: &Self, value| {
            !matches!(value, Value::Literal(_)) && check.state.flexible(value).is_none()
        };
        Ok(Some(
            if !dropped
                && ((waits(self, left_now) && !other.closed.is_empty())
                    || (waits(self, right_now) && !one.closed.is_empty())
                    || (waits(self, left_now) && other.rest.is_none())
                    || (waits(self, right_now) && one.rest.is_none()))
            {
                Next::Answer(self.different())
            } else {
                pair(left_now, right_now)
            },
        ))
    }

    /// Whether a value is known, with no type found, to be of a type
    /// all of whose values convert: a variable of a proposition or of a
    /// token type, what a lemma or a constructor of a proposition gives,
    /// and a call or a field of one of those. O(1) beside the class of
    /// the type of a variable, which is kept.
    pub(crate) fn single(&mut self, value: Value<R::Unknown>) -> Answer<bool> {
        let head = match value {
            Value::Local(local) => Head::Local(local),
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                if !node.plain {
                    return Ok(false);
                }
                node.head
            }
            Value::Rigid(rigid) => {
                let global = self.state.region.rigids[rigid.0].global();
                return Ok(self.state.gives_proof(&self.work, global));
            }
            _ => return Ok(false),
        };
        match head {
            Head::Local(local) => {
                let type_ = self.state.region.locals[local.0].type_;
                self.single_type(type_)
            }
            Head::Definition(mention) => Ok(self.state.gives_proof(&self.work, mention.global())),
            Head::Member(rigid) => {
                let global = self.state.region.rigids[rigid.0].global();
                Ok(self.state.gives_proof(&self.work, global))
            }
            Head::Ap(_) | Head::Decided(_) => Ok(true),
            Head::Unknown(_) | Head::Cast(_) | Head::Join(..) | Head::Unopened(_) => Ok(false),
        }
    }

    /// Whether a type is known to be a proposition or a token type. A
    /// type that waits on an unknown is not known to be.
    pub(crate) fn single_type(&mut self, type_: Value<R::Unknown>) -> Answer<bool> {
        match self.class_of(type_) {
            Ok(class) => Ok(class.single()),
            Err(crate::rules::run::Refusal::Stuck(_)) => Ok(false),
            Err(crate::rules::run::Refusal::Wrong(Wrong::NotAType)) => Ok(false),
            Err(
                crate::rules::run::Refusal::Wrong(wrong)
                | crate::rules::run::Refusal::Differs(wrong, _),
            ) => Err(wrong),
        }
    }

    /// The positions of the arguments of a member that are declared of
    /// a proposition or of a token type: where they start in the region's
    /// run of them, where the member takes `count` arguments and one at
    /// least is such. Found once for each member in a check, O(its
    /// binders).
    fn skipped_positions(&mut self, global: Global, count: u32) -> Answer<Option<u32>> {
        let key = (global.source.0, global.member);
        if self.state.shortcuts.kept
            && let Some(&(start, length, any)) = self.state.region.skipped.get(&key)
        {
            return Ok((any && length == count).then_some(start));
        }
        let declared = self.state.type_by_rule(&self.work, global)?;
        let mut positions = Vec::new();
        if let Value::FunctionType(closure) = self.weak_head(declared)? {
            let mut telescope = self.telescope_of(closure)?;
            while telescope.given() < telescope.count() {
                let type_ = self.parameter(&telescope)?;
                match self.class_of(type_) {
                    Ok(class) => positions.push(class.single()),
                    // Not known yet: nothing is kept.
                    Err(crate::rules::run::Refusal::Stuck(_)) => return Ok(None),
                    Err(
                        crate::rules::run::Refusal::Wrong(wrong)
                        | crate::rules::run::Refusal::Differs(wrong, _),
                    ) => return Err(wrong),
                }
                self.bind(&mut telescope)?;
            }
        }
        let start = self.state.region.skipped_positions.len() as u32;
        let (length, any) = (positions.len() as u32, positions.contains(&true));
        self.state.region.skipped_positions.extend(positions);
        self.state.region.skipped.insert(key, (start, length, any));
        Ok((any && length == count).then_some(start))
    }

    /// Whether the pair of arguments at a position is not compared: the
    /// position is declared of a proposition, and neither is an unknown
    /// that the comparison could solve.
    fn skips(&self, skipped: Option<u32>, position: u32, pair: [Value<R::Unknown>; 2]) -> bool {
        skipped.is_some_and(|start| {
            self.state.region.skipped_positions[(start + position) as usize]
                && !pair.iter().any(|value| matches!(value, Value::Unknown(_)))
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
    fn compare_equalities<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Option<Conversion<R::Unknown, A>>> {
        let equality = |check: &Self, value| match value {
            Value::Rigid(rigid) => check.equality_of(check.state.region.rigids[rigid.0]),
            _ => None,
        };
        let (one, other) = (equality(self, left), equality(self, right));
        if one.is_none() && other.is_none() {
            return Ok(None);
        }
        let as_sides = |check: &mut Self,
                        one: crate::rules::equality::Equality<R::Unknown>,
                        other: crate::rules::equality::Equality<R::Unknown>,
                        mode|
         -> Answer<Conversion<R::Unknown, A>> {
            let trial = check.trial();
            let same = check
                .state
                .same_global(one.former.global(), other.former.global());
            let mut written = check.equal_if(same);
            for (one, other) in [
                (one.of, other.of),
                (one.left, other.left),
                (one.right, other.right),
            ] {
                if written.ends() {
                    break;
                }
                let next = check.compare(one, other, mode)?;
                written = check.and(written, next);
            }
            // The sides of two formers that differ stand at no one place.
            let written = Self::nothing_beside(written, same);
            // As written, what does not show the two one is given up.
            if written.differs() || (mode == Mode::AsWritten && !written.is_equal()) {
                check.give_up(trial);
            }
            Ok(written)
        };
        if let (Some(one), Some(other)) = (one, other)
            && self.state.rows_depth == 0
        {
            let written = as_sides(self, one, other, mode)?;
            if !written.differs() {
                return Ok(Some(written));
            }
        }
        let row = |check: &mut Self, equality, value| match equality {
            Some(equality) => check.row(equality),
            None => Ok(Some(crate::rules::equality::Row::Type(value))),
        };
        let both = one.is_some() && other.is_some();
        let rows = (row(self, one, left)?, row(self, other, right)?);
        if let (Some(one), Some(other)) = (one, other)
            && self.state.rows_depth > 0
            && !matches!(rows, (Some(_), Some(_)))
        {
            let written = as_sides(self, one, other, mode)?;
            if !written.differs() {
                return Ok(Some(written));
            }
        }
        // Of two equalities, one that stands for nothing else is compared
        // as it is with what the other stands for:
        // `Equal(natural(a), natural(b))` beside the `Equal(a, b)` of two
        // integers of a fixed type.
        let (one_row, other_row) = match rows {
            (Some(one), Some(other)) => (one, other),
            (Some(one), None) if both => (one, crate::rules::equality::Row::Type(right)),
            (None, Some(other)) if both => (crate::rules::equality::Row::Type(left), other),
            _ => return Ok(Some(self.different())),
        };
        // The row of the equality of two applications of a `type` that
        // holds itself holds that equality again. The rows are
        // unfoldings, so two equalities are one where no depth of their
        // rows tells them apart: a pair met inside its own rows is one.
        // This is how two recursive types are compared (recalled, not
        // read: Amadio and Cardelli, "Subtyping recursive types", TOPLAS
        // 1993). Only an equality of types holds itself so: the rows of
        // an equality of values go down the fields of the sides, which
        // end. O(the pairs of types in work) comparisons as written.
        let of_types = match one.or(other) {
            Some(equality) => matches!(self.weak_head(equality.of)?, Value::Sort(..)),
            None => false,
        };
        if of_types {
            for at in 0..self.state.rows_in_work.len() {
                let [earlier_left, earlier_right] = self.state.rows_in_work[at];
                let trial = self.trial();
                let same = self
                    .compare::<No>(left, earlier_left, Mode::AsWritten)?
                    .is_equal()
                    && self
                        .compare::<No>(right, earlier_right, Mode::AsWritten)?
                        .is_equal();
                if same {
                    return Ok(Some(Conversion::Equal));
                }
                self.passed_over(trial);
            }
            self.state.rows_in_work.push([left, right]);
        }
        self.state.rows_depth += 1;
        let answer = self.rows_one(one_row, other_row, mode);
        self.state.rows_depth -= 1;
        if of_types {
            self.state.rows_in_work.pop();
        }
        answer.map(Some)
    }

    /// The binders of a type that is read as a function type: a function
    /// type, or a row type.
    fn binders_of(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Answer<Option<crate::rules::typing::Telescope>> {
        Ok(match type_ {
            Value::FunctionType(closure) => Some(self.telescope_of(closure)?),
            Value::Over(over) => Some(self.over_telescope(over)?),
            _ => None,
        })
    }

    /// Whether what two equalities stand for is one.
    fn rows_one<A: Difference<R::Unknown>>(
        &mut self,
        left: crate::rules::equality::Row<R::Unknown>,
        right: crate::rules::equality::Row<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        use crate::rules::equality::Row;
        let mut compare = |check: &mut Self, one, other| check.compare(one, other, mode);
        match (left, right) {
            // A type a row gives is mentioned at no level of its own: an
            // equality is at every level.
            (Row::Type(one), Row::Type(other)) => {
                self.levels_aside(|check| check.compare(one, other, mode))
            }
            (Row::Type(type_), row) | (row, Row::Type(type_)) => {
                match self.row_of_binders(type_)? {
                    Some(binders) => self.nested(|check| check.rows_one(row, binders, mode)),
                    None => Ok(self.different()),
                }
            }
            (Row::Pointwise(one), Row::Pointwise(other)) => {
                self.telescopes_one(one, other, true, &mut compare)
            }
            (Row::Fields(one, _), Row::Fields(other, _)) => {
                self.telescopes_one(one, other, false, &mut compare)
            }
            _ => Ok(self.different()),
        }
    }

    /// Whether two mentions of one `type`, former or constructor are one:
    /// a former fits another where its covariant levels are at most the
    /// other's.
    pub(crate) fn rigids_one(
        &mut self,
        left: crate::rules::value::RigidNode,
        right: crate::rules::value::RigidNode,
        fit: bool,
    ) -> Answer<bool> {
        let former = matches!(
            self.state
                .declaration(&self.work, left.global(), Part::Kind),
            Some(Declaration::Former { .. })
        );
        let kind = if fit && former {
            OneKind::Fits
        } else {
            OneKind::Mentions
        };
        self.mentions_one(left.mention, right.mention, kind)
    }

    /// Whether a value that waits is a call of its head.
    fn is_call(&self, value: Value<R::Unknown>) -> bool {
        let Value::Neutral(mut neutral) = value else {
            return false;
        };
        loop {
            let node = self.state.region.neutrals[neutral.0];
            match node.of {
                Some(of) => neutral = of,
                None => return matches!(node.elimination, Some(Elimination::Apply(_))),
            }
        }
    }

    /// Two values that wait on one head, compared as written: what
    /// eliminates them is one, and where the head is a definition the two
    /// mentions of it are one, their levels equal by variance, binder
    /// levels aside where both are calls.
    pub(crate) fn written_one<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let written = self.compare_spines_of(left, right, mode)?;
        if written.differs() {
            return Ok(written);
        }
        // The two mentions are one beside their spines: where those are
        // blocked, the answer is once they are solved.
        let (Some(Head::Definition(left_mention)), Some(Head::Definition(right_mention))) =
            (self.head(left), self.head(right))
        else {
            return Ok(written);
        };
        let kind = if self.is_call(left) && self.is_call(right) {
            OneKind::Calls
        } else {
            OneKind::Mentions
        };
        let one = self.mentions_one(left_mention, right_mention, kind)?;
        let next = self.equal_if(one);
        Ok(self.and(written, next))
    }

    /// What a member with no body gives at its arguments, read by a
    /// rule of computation on the member. O(1) where it has none.
    fn declared_call_read(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Value::Rigid(rigid) = value else {
            return Ok(None);
        };
        if let crate::rules::computation::Reading::Read(read) = self.rule_step(value)? {
            return Ok(Some(read));
        }
        // A call used whole whose result names its value, or is one side
        // of a decision (`equation.rs`).
        self.nested(|check| check.declared_value(rigid))
    }

    /// The unknown not solved yet that an argument of the held call at the
    /// bottom of the spine of `neutral` holds: once it is solved the call
    /// may be closed, so what read it as open waits on it. O(the
    /// arguments).
    fn held_waits(&mut self, neutral: Neutral<R::Unknown>) -> Result<Option<R::Unknown>, Wrong> {
        let spine = self.spine(neutral);
        let Some(call) = self.definition_called(&spine) else {
            return Ok(None);
        };
        if !self
            .state
            .only_when_closed(&self.work, call.mention.global())
        {
            return Ok(None);
        }
        for position in 0..call.arguments.count {
            let argument = self
                .state
                .region
                .value(call.arguments.start + position)
                .ok_or(Wrong::Malformed)?;
            if let Some(unknown) = self.unknown_held(argument)? {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// The unknown a held call on one side waits on, where the other side
    /// is a number: none where neither side is such a call, or its
    /// arguments hold none. O(1) where no head is held.
    fn held_against_number(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Option<R::Unknown>, Wrong> {
        for (one, other) in [(left, right), (right, left)] {
            let Value::Neutral(neutral) = one else {
                continue;
            };
            let Head::Definition(held) = self.state.region.neutrals[neutral.0].head else {
                continue;
            };
            if self.state.only_when_closed(&self.work, held.global())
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
    /// `anyway`, whatever its arguments, a step not kept. None where the
    /// bottom is no such call or its arguments are not closed.
    ///
    /// Time: the walk of the arguments, to the first that is not closed,
    /// then one step and one elimination for each level of the spine.
    pub(crate) fn held_step(
        &mut self,
        neutral: Neutral<R::Unknown>,
        anyway: bool,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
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
        spine: &Spine<R::Unknown>,
        anyway: bool,
    ) -> Result<Option<Stepped<R::Unknown>>, Wrong> {
        let Some(DefinitionCalled {
            at,
            head: of,
            mention,
            arguments,
        }) = self.definition_called(spine)
        else {
            return Ok(None);
        };
        if !self.state.only_when_closed(&self.work, mention.global()) {
            return Ok(None);
        }
        if !anyway {
            for position in 0..arguments.count {
                let argument = self
                    .state
                    .region
                    .value(arguments.start + position)
                    .ok_or(Wrong::Malformed)?;
                if !self.is_closed(argument)? {
                    return Ok(None);
                }
            }
        }
        let Some(function) = self.state.unfolded(&self.work, of)? else {
            return Ok(None);
        };
        let value =
            self.state
                .eliminate_value(&self.work, function, Elimination::Apply(arguments))?;
        if anyway {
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
    pub(crate) fn operands_step(
        &mut self,
        spine: &Spine<R::Unknown>,
    ) -> Result<Option<Stepped<R::Unknown>>, Wrong> {
        let found =
            spine.nodes().iter().enumerate().find_map(|(at, &node)| {
                Some((at, node, self.state.computed_call(&self.work, node)?))
            });
        let Some((at, neutral, call)) = found else {
            return Ok(None);
        };
        let given = crate::rules::evaluate::State::arguments_given(&call);
        let mut values = Vec::with_capacity(given as usize);
        let mut opened = false;
        for position in 0..given {
            let mut value = self.state.argument_of(&call, position)?;
            if (call.first..call.first + call.operands).contains(&position) {
                let head = self.weak_head(value)?;
                if !matches!(head, Value::Neutral(_))
                    || self.state.float_bits(&self.work, head).is_some()
                {
                    opened |= head != self.state.force(&self.work, value)?;
                    value = head;
                }
            }
            values.push(value);
        }
        if !opened {
            return Ok(None);
        }
        let node = self.state.region.neutrals[neutral.0];
        let arguments = self.state.run_of(&values);
        let value =
            self.state
                .region
                .neutral(node.head, node.of, Some(Elimination::Apply(arguments)));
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
    pub(crate) fn repeated_step(
        &mut self,
        spine: &Spine<R::Unknown>,
    ) -> Result<Option<Stepped<R::Unknown>>, Wrong> {
        let Head::Unopened(closure) = self.state.region.neutrals[spine.lowest().0].head else {
            return Ok(None);
        };
        let closure = self.state.region.closures[closure.0];
        let Some(count) = self.state.repeated_count(&self.work, closure)? else {
            return Ok(None);
        };
        let copies = match self.closed_natural(count)? {
            Some(count) => crate::rules::evaluate::Copies::Closed(count),
            None => {
                let Some((_, replicate)) =
                    self.stated_mention(luminus_terms::Stating::Replicate, None)?
                else {
                    return Ok(None);
                };
                crate::rules::evaluate::Copies::Open { count, replicate }
            }
        };
        match self.state.array_at(&self.work, closure, copies)? {
            Value::Neutral(neutral)
                if matches!(
                    self.state.region.neutrals[neutral.0].head,
                    Head::Unopened(_)
                ) =>
            {
                Ok(None)
            }
            value => Ok(Some(Stepped::kept(spine, 0, value))),
        }
    }

    /// A neutral with its head opened; none where its head does not
    /// open. A call that is stuck is read by a rule of computation
    /// before it is opened to what it waits on (`computation.rs`).
    ///
    /// A neutral that nothing opens is kept as such while what it read
    /// holds (`Region::stuck`), and one that waits on its head is told
    /// so by its head (`State::waits_on_its_head`): finding it out walks
    /// its spine to the head, and a comparison of two spines asks at
    /// each level, the square of the depth where each level walked.
    fn opened(&mut self, neutral: Neutral<R::Unknown>) -> Result<Option<Value<R::Unknown>>, Wrong> {
        if self.state.waits_on_its_head(&self.work, neutral)
            || self.state.waits(&self.work, neutral, true)
        {
            return Ok(None);
        }
        let start = self.reading_starts();
        if let Some(read) = self.rule_step_where_stuck(neutral)? {
            return Ok(Some(read));
        }
        if let Some(opened) = self.state.stepped(&self.work, neutral)? {
            return Ok(Some(opened));
        }
        let opened = self.compared_step(neutral)?;
        if opened.is_none() {
            self.waits_whole(neutral, start);
        }
        Ok(opened)
    }

    /// Keeps that nothing opens a neutral, with what was read since
    /// `start`. What it eliminates has the same head, the same calls on
    /// the way to it and the same `match` nearest it, so nothing opens
    /// that either: the spine is marked down to where it is marked
    /// already, once for all its levels. A cast computes with what
    /// eliminates it, and a rule of computation reads what is on the
    /// way from where it is asked: there only the neutral asked is
    /// known not to open.
    pub(crate) fn waits_whole(
        &mut self,
        neutral: Neutral<R::Unknown>,
        start: crate::rules::value::ReadingStart,
    ) {
        // A rule of computation reads the calls on the way from the
        // neutral asked, so where rules are in force only that one is
        // known not to open.
        let rules = self.in_force.any();
        let whole = !rules && !matches!(self.state.region.neutrals[neutral.0].head, Head::Cast(_));
        let mut at = Some(neutral);
        while let Some(here) = at {
            if here != neutral && self.state.waits(&self.work, here, true) {
                break;
            }
            self.state.keep_waiting(&self.work, here, start, true);
            at = self.state.region.neutrals[here.0].of.filter(|_| whole);
        }
    }

    /// A value that waits, opened one step: a binding as its value, and a
    /// neutral with its head opened.
    pub(crate) fn opened_value(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        match value {
            Value::Local(local) => Ok(self.state.opened_local(local)),
            Value::Neutral(neutral) => self.opened(neutral),
            _ => Ok(None),
        }
    }

    fn head(&self, value: Value<R::Unknown>) -> Option<Head<R::Unknown>> {
        match value {
            Value::Local(local) => Some(Head::Local(local)),
            Value::Neutral(neutral) => Some(self.state.region.neutrals[neutral.0].head),
            _ => None,
        }
    }

    /// The function type a value is cast to, where the value is a cast
    /// alone that waits and the type it is cast to is a function type.
    fn cast_to_function(&mut self, value: Value<R::Unknown>) -> Answer<Option<Closure>> {
        let Value::Neutral(neutral) = value else {
            return Ok(None);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (Head::Cast(cast), None) = (node.head, node.of) else {
            return Ok(None);
        };
        let to = self.state.region.casts[cast.0].to;
        Ok(match self.weak_head(to)? {
            Value::FunctionType(closure) => Some(closure),
            _ => None,
        })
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
    fn opened_side(
        &mut self,
        value: Value<R::Unknown>,
        mode: Mode,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let spine = match value {
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                node.of
                    .is_some_and(|of| self.state.region.neutrals[of.0].of.is_some())
            }
            _ => false,
        };
        if !spine && mode != Mode::Opened {
            return self.opened_value(value);
        }
        let weak = self.weak_head(value)?;
        Ok((weak != value).then_some(weak))
    }

    /// When the head of a value that waits is opened, among heads that
    /// open: a binding before a definition, the binding bound later first,
    /// and the definition of greater height first. None for a head that
    /// never opens.
    fn opening_order(&self, head: Head<R::Unknown>) -> Option<(u8, u32)> {
        match head {
            Head::Local(local) => self.state.region.locals[local.0]
                .value
                .map(|_| (1, local.0.index() as u32)),
            Head::Definition(mention) => Some((0, self.state.height(&self.work, mention.global()))),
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

    /// Two values that wait, a local or a neutral each.
    fn compare_waiting<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
        fit: bool,
    ) -> Answer<Next<R::Unknown, A>> {
        let (Some(left_head), Some(right_head)) = (self.head(left), self.head(right)) else {
            return Err(Wrong::Malformed);
        };
        let same = match (left_head, right_head) {
            (Head::Local(left), Head::Local(right)) => left == right,
            (Head::Definition(left), Head::Definition(right)) => {
                self.state.same_global(left.global(), right.global())
            }
            // Two casts are compared by their parts, and two proofs the
            // checker wrote are one.
            (Head::Cast(_), Head::Cast(_))
            | (Head::Ap(_), Head::Ap(_))
            | (Head::Decided(_), Head::Decided(_)) => true,
            // Two moves are one where they are one term in one place.
            (Head::Unopened(left), Head::Unopened(right)) => {
                let (left, right) = (
                    self.state.region.closures[left.0],
                    self.state.region.closures[right.0],
                );
                self.state.same_term(left, right) && left.environment == right.environment
            }
            // What two declared members give is compared with the
            // members at their arguments.
            (Head::Member(_), Head::Member(_)) => true,
            // Two join points of one statement of one term, compared by
            // what the term reads of their scopes.
            (Head::Join(left, at), Head::Join(right, there)) => {
                at == there
                    && self.state.same_term(
                        self.state.region.closures[left.0],
                        self.state.region.closures[right.0],
                    )
            }
            _ => false,
        };
        let (left_order, right_order) = (
            self.opening_order(left_head),
            self.opening_order(right_head),
        );
        if mode == Mode::AsWritten {
            return Ok(Next::Answer(if same {
                self.written_one(left, right, mode)?
            } else {
                self.matches_alike(left, right, mode)?
            }));
        }
        // A held definition opens against a value of another head,
        // whatever its arguments.
        if !same {
            for (one, one_head, other, left_side) in [
                (left, left_head, right, true),
                (right, right_head, left, false),
            ] {
                if let (Value::Neutral(neutral), Head::Definition(held)) = (one, one_head)
                    && self.state.only_when_closed(&self.work, held.global())
                {
                    // Against a number the call is an atom, and the
                    // linear forms, read before, have answered.
                    if self.is_arithmetic(other) {
                        if self.held_step(neutral, false)?.is_none() {
                            return Ok(Next::Answer(self.different()));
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
                    return Ok(Next::Pair {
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
                return Ok(Next::Pair {
                    before: Conversion::Equal,
                    left: left_opened.unwrap_or(left),
                    right: right_opened.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
            let written = if same {
                self.written_one(left, right, mode)?
            } else {
                self.matches_alike(left, right, mode)?
            };
            return Ok(Next::Answer(self.unless_one_value(written, left)?));
        }
        if same && mode == Mode::Lazy {
            // Tried as written: what it kept goes where it does not show
            // the two to be one.
            let trial = self.trial();
            if self
                .written_one::<No>(left, right, Mode::AsWritten)?
                .is_equal()
            {
                return Ok(Next::Answer(Conversion::Equal));
            }
            self.passed_over(trial);
        }
        // Of two different heads the one that opens first is opened, and
        // both where neither comes first; of two of one head, both.
        let (open_left, open_right) = if same || mode == Mode::Opened {
            (true, true)
        } else {
            (left_order >= right_order, right_order >= left_order)
        };
        let mut left_opened = if open_left {
            self.opened_side(left, mode)?
        } else {
            None
        };
        let mut right_opened = if open_right {
            self.opened_side(right, mode)?
        } else {
            None
        };
        if left_opened.is_none() && right_opened.is_none() && !same {
            // The one chosen does not open: the other may.
            left_opened = self.opened_side(left, mode)?;
            right_opened = self.opened_side(right, mode)?;
        }
        Ok(match (left_opened, right_opened) {
            (None, None) => {
                let written = if same {
                    self.written_one(left, right, mode)?
                } else {
                    self.matches_alike(left, right, mode)?
                };
                // A cast that waits between two function types is a
                // function up to eta: both are called on new variables,
                // where the cast computes.
                if written.differs() {
                    let between = match self.cast_to_function(left)? {
                        Some(to) => Some(to),
                        None => self.cast_to_function(right)?,
                    };
                    if let Some(to) = between {
                        let mut telescope = self.telescope_of(to)?;
                        let count = telescope.count();
                        let given = self.state.region.reserve(count as usize);
                        for position in 0..count {
                            let variable = self.bind(&mut telescope)?;
                            self.state.region.give(given.start + position, variable);
                        }
                        return Ok(Next::Pair {
                            before: Conversion::Equal,
                            left: self.state.applied(&self.work, left, given)?,
                            right: self.state.applied(&self.work, right, given)?,
                            mode,
                            keeps: false,
                        });
                    }
                }
                Next::Answer(self.unless_one_value(written, left)?)
            }
            (Some(left_value), Some(right_value)) if same => {
                let opened = self.compare_towards(left_value, right_value, Mode::Opened, fit)?;
                // At last, the two are one where their arguments are: what
                // the arguments leave blocked is solved from, as their
                // pairs make the two one.
                Next::Answer(match opened {
                    Conversion::Blocked(_) if self.state.at_last => {
                        match self.written_one(left, right, Mode::Lazy)? {
                            Conversion::Apart(_) => opened,
                            written => written,
                        }
                    }
                    _ => opened,
                })
            }
            (left_value, right_value) => Next::Pair {
                before: Conversion::Equal,
                left: left_value.unwrap_or(left),
                right: right_value.unwrap_or(right),
                mode,
                keeps: true,
            },
        })
    }

    /// A value that waits against one that does not: the first is opened
    /// where it opens, and eta answers where it does not. `right` says
    /// the value that waits is the right one of the pair asked.
    fn compare_with_waiting<A: Difference<R::Unknown>>(
        &mut self,
        waiting: Value<R::Unknown>,
        other: Value<R::Unknown>,
        mode: Mode,
        right: bool,
    ) -> Answer<Next<R::Unknown, A>> {
        if mode == Mode::AsWritten {
            return Ok(Next::Answer(self.different()));
        }
        match self.compare_with_waiting_by_eta(waiting, other, mode, right)? {
            // A proof that waits, as a `match` does, against one that is
            // written.
            Next::Answer(written @ Conversion::Apart(_)) => {
                Ok(Next::Answer(self.unless_one_value(written, waiting)?))
            }
            next => Ok(next),
        }
    }

    fn compare_with_waiting_by_eta<A: Difference<R::Unknown>>(
        &mut self,
        waiting: Value<R::Unknown>,
        other: Value<R::Unknown>,
        mode: Mode,
        right: bool,
    ) -> Answer<Next<R::Unknown, A>> {
        // Nothing is tried as written against a value that does not
        // wait, so the one that waits is opened to its weak head at
        // once: a step at a time would run each level of its spine
        // again at every step of the head (`evaluate.rs`,
        // `towards_weak_head`).
        let mut opened = self.weak_head(waiting)?;
        // A held definition opens against a value that does not wait,
        // whatever its arguments, but a number, where it is an atom.
        if opened == waiting
            && let Value::Neutral(neutral) = waiting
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
            return Ok(Next::Pair {
                before: Conversion::Equal,
                left,
                right,
                mode,
                keeps: true,
            });
        }
        let (fields, skipped) = match other {
            Value::Function(function) => {
                return self.compare_with_function(waiting, function, mode);
            }
            Value::Tuple(tuple) => {
                let fields = self.state.region.tuples[tuple.0].fields;
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Next::Answer(self.different()));
                };
                if record.constructor.is_some() || record.fields() != fields.count {
                    return Ok(Next::Answer(self.different()));
                }
                (fields, 0)
            }
            Value::Rigid(rigid) => {
                let rigid = self.state.region.rigids[rigid.0];
                // An equality against a type that waits: what it stands
                // for, where that is a type of its own.
                if let Some(equality) = self.equality_of(rigid) {
                    return Ok(match self.row(equality)? {
                        Some(crate::rules::equality::Row::Type(type_)) => {
                            let (left, right) = if right {
                                (type_, waiting)
                            } else {
                                (waiting, type_)
                            };
                            Next::Pair {
                                before: Conversion::Equal,
                                left,
                                right,
                                mode,
                                keeps: false,
                            }
                        }
                        _ => Next::Answer(self.different()),
                    });
                }
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Next::Answer(self.different()));
                };
                let same = record.constructor.is_some_and(|constructor| {
                    self.state.same_global(constructor.global(), rigid.global())
                });
                let fields = rigid.arguments.unwrap_or(Arguments::NONE);
                if !same || fields.count != record.parameters + record.fields() {
                    return Ok(Next::Answer(self.different()));
                }
                (fields, record.parameters)
            }
            _ => return Ok(Next::Answer(self.different())),
        };
        // Each field against that field of the value that waits; the last
        // pair is left to the caller's loop.
        let count = fields.count - skipped;
        let mut answer = Conversion::Equal;
        for field in 0..count {
            let written = self
                .state
                .region
                .value(fields.start + skipped + field)
                .ok_or(Wrong::Malformed)?;
            let projected = self.state.project(&self.work, waiting, field)?;
            if field + 1 == count {
                return Ok(Next::Pair {
                    before: answer,
                    left: written,
                    right: projected,
                    mode,
                    keeps: false,
                });
            }
            let next = self.compare(written, projected, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(Next::Answer(answer))
    }

    /// Eta of functions: a function and a value that waits are one where
    /// the body and the value at the same new variables are.
    fn compare_with_function<A: Difference<R::Unknown>>(
        &mut self,
        waiting: Value<R::Unknown>,
        function: Closure,
        mode: Mode,
    ) -> Answer<Next<R::Unknown, A>> {
        let mut telescope = self.telescope_of(function)?;
        let count = telescope.count();
        let given = self.state.region.reserve(count as usize);
        for position in 0..count {
            let variable = self.bind(&mut telescope)?;
            self.state.region.give(given.start + position, variable);
        }
        let body = self.result(&telescope)?;
        let applied = self.state.applied(&self.work, waiting, given)?;
        Ok(Next::Pair {
            before: Conversion::Equal,
            left: body,
            right: applied,
            mode,
            keeps: false,
        })
    }

    /// The fields of the type of a value that waits, where that type is a
    /// record.
    pub(crate) fn record_of(
        &mut self,
        waiting: Value<R::Unknown>,
    ) -> Answer<Option<crate::rules::typing::Record>> {
        match self.type_of_waiting(waiting)? {
            Some(type_) => self.record(type_),
            None => Ok(None),
        }
    }

    /// What two values that wait and differ as written come to: equal
    /// where their type has one value.
    fn unless_one_value<A: Difference<R::Unknown>>(
        &mut self,
        written: Conversion<R::Unknown, A>,
        waiting: Value<R::Unknown>,
    ) -> Answer<Conversion<R::Unknown, A>> {
        if !written.differs() {
            return Ok(written);
        }
        let Some(type_) = self.type_of_waiting(waiting)? else {
            return Ok(written);
        };
        let one = match self.walk(&mut OneValue, type_) {
            Ok(one) => one,
            Err(Refusal::Stuck(_)) => false,
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
        };
        Ok(self.equal_if(one))
    }

    /// Equal, or different as the turn in work found (`different`).
    fn equal_if<A: Difference<R::Unknown>>(&mut self, equal: bool) -> Conversion<R::Unknown, A> {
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
    fn member_gives(
        &mut self,
        rigid: crate::rules::value::Rigid,
    ) -> Answer<Option<Value<R::Unknown>>> {
        let member = self.state.region.rigids[rigid.0];
        let declared = self.state.declared_type(&self.work, member.mention)?;
        let Some(given) = member.arguments else {
            return Ok(Some(declared));
        };
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        for position in 0..given.count {
            let argument = self.state.region.value(given.start + position);
            self.give(&mut telescope, argument.ok_or(Wrong::Malformed)?)?;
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
    pub fn matched_type(
        &mut self,
        waiting: Value<R::Unknown>,
    ) -> Answer<Option<Value<R::Unknown>>> {
        let Some(type_) = self.type_of_waiting(waiting)? else {
            return Ok(None);
        };
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(Some(type_));
        };
        let node = self.state.region.rigids[rigid.0];
        let (
            Some(Known::Former {
                cells: Some([list, content]),
                ..
            }),
            Some(given),
        ) = (self.known_name(node.global()), node.arguments)
        else {
            return Ok(Some(type_));
        };
        let held = self
            .state
            .region
            .value(given.start)
            .ok_or(Wrong::Malformed)?;
        if let Some(content) = self.library_applied(
            crate::rules::stated::StatedRow::Content,
            Known::Content,
            &[held],
        )? && let Some(cells) = self.library_applied(
            crate::rules::stated::StatedRow::List,
            Known::List,
            &[content],
        )? {
            return Ok(Some(cells));
        }
        let reading = node.mention.reading();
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
    pub(crate) fn applied_to(
        &mut self,
        function: Value<R::Unknown>,
        values: &[Value<R::Unknown>],
    ) -> Result<Value<R::Unknown>, Wrong> {
        if values.is_empty() {
            return Ok(function);
        }
        let given = self.state.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.state
                .region
                .give(given.start + position as u32, *value);
        }
        self.state.applied(&self.work, function, given)
    }

    /// The type of a value that waits: a variable, a neutral, or what a
    /// declared member gives; none where it is not found.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn type_of_waiting(
        &mut self,
        waiting: Value<R::Unknown>,
    ) -> Answer<Option<Value<R::Unknown>>> {
        let neutral = match waiting {
            Value::Local(local) => return Ok(Some(self.state.region.locals[local.0].type_)),
            Value::Neutral(neutral) => neutral,
            // What a declared member gives, with no elimination after it.
            Value::Rigid(rigid)
                if self
                    .state
                    .has_no_body(&self.work, self.state.region.rigids[rigid.0].global()) =>
            {
                return self.member_gives(rigid);
            }
            _ => return Ok(None),
        };
        // The eliminations from the neutral in to its head, or to one
        // whose type is kept. The type of each rests on what was read
        // for those below it.
        let start = self.reading_starts();
        let mut pending = Vec::new();
        let mut at = Some(neutral);
        let mut type_ = None;
        while let Some(neutral) = at {
            if self.state.shortcuts.neutral_types
                && let Some(kept) = self
                    .state
                    .region
                    .neutral_types
                    .get(neutral, |unknown| self.work.solution(unknown).is_none())
            {
                type_ = Some(self.state.region.answer(kept));
                break;
            }
            pending.push(neutral);
            at = self.state.region.neutrals[neutral.0].of;
        }
        while let Some(neutral) = pending.pop() {
            let node = self.state.region.neutrals[neutral.0];
            let (before, eliminated) = match (type_, node.of) {
                (Some(type_), Some(of)) => (type_, Value::Neutral(of)),
                _ => match node.head {
                    Head::Local(local) => {
                        (self.state.region.locals[local.0].type_, Value::Local(local))
                    }
                    Head::Definition(mention) => (
                        self.state.declared_type(&self.work, mention)?,
                        Value::Neutral(neutral),
                    ),
                    Head::Cast(cast) => {
                        (self.state.region.casts[cast.0].to, Value::Neutral(neutral))
                    }
                    // What a declared member gives at its arguments.
                    Head::Member(rigid) => {
                        let Some(gives) = self.member_gives(rigid)? else {
                            return Ok(None);
                        };
                        (gives, Value::Rigid(rigid))
                    }
                    Head::Join(sequence, cursor) => {
                        let node = self.state.region.closures[sequence.0];
                        let (type_, _, _) = self.state.join_statement(&self.work, node, cursor)?;
                        let type_ = self.state.evaluate(
                            &self.work,
                            node.instance,
                            type_,
                            node.environment,
                        )?;
                        (type_, Value::Neutral(neutral))
                    }
                    // A decided hole is of its goal.
                    Head::Decided(closure) => {
                        let node = self.state.region.closures[closure.0];
                        let luminus_terms::Form::Decided { goal, .. } =
                            self.state.form(&self.work, node.instance, node.term)
                        else {
                            return Err(Wrong::Malformed);
                        };
                        let type_ = self.state.evaluate(
                            &self.work,
                            node.instance,
                            goal,
                            node.environment,
                        )?;
                        (type_, Value::Neutral(neutral))
                    }
                    // A move, and an array that repeats an item a count
                    // that is no closed number, is of the type its term
                    // states.
                    Head::Unopened(closure) => {
                        let node = self.state.region.closures[closure.0];
                        let stated = match self.state.form(&self.work, node.instance, node.term) {
                            luminus_terms::Form::Cut { pieces, .. } => pieces,
                            luminus_terms::Form::Mend { type_, .. }
                            | luminus_terms::Form::Array { type_, .. } => type_,
                            _ => return Err(Wrong::Malformed),
                        };
                        let type_ = self.state.evaluate(
                            &self.work,
                            node.instance,
                            stated,
                            node.environment,
                        )?;
                        (type_, Value::Neutral(neutral))
                    }
                    Head::Unknown(_) | Head::Ap(_) => return Ok(None),
                },
            };
            let after = match node.elimination {
                None => before,
                Some(Elimination::Apply(arguments)) => {
                    let Value::FunctionType(closure) = self.weak_head(before)? else {
                        return Ok(None);
                    };
                    let mut telescope = self.telescope_of(closure)?;
                    for position in 0..arguments.count {
                        let argument = self.state.region.value(arguments.start + position);
                        self.give(&mut telescope, argument.ok_or(Wrong::Malformed)?)?;
                    }
                    match self.call_result(eliminated, &telescope) {
                        Ok(result) => result,
                        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                            return Err(wrong);
                        }
                        Err(Refusal::Stuck(_)) => return Ok(None),
                    }
                }
                Some(Elimination::Match(closure)) => {
                    let node = self.state.region.closures[closure.0];
                    self.state
                        .enter_branch(&self.work, node, Arm::Motive, &[eliminated])?
                }
                // A sequence that stopped holds no motive: its type is
                // that expected of it, which the value does not say.
                Some(Elimination::Take(..)) => return Ok(None),
                Some(Elimination::Address(type_, _)) => {
                    let node = self.state.region.closures[type_.0];
                    self.state
                        .evaluate(&self.work, node.instance, node.term, node.environment)?
                }
                Some(Elimination::Project(field)) => {
                    let Some(record) = self.record(before)? else {
                        return Ok(None);
                    };
                    let fields = record.fields();
                    let (Some(mut telescope), true) = (record.telescope, field < fields) else {
                        return Ok(None);
                    };
                    for earlier in 0..field {
                        let projected = self.state.project(&self.work, eliminated, earlier)?;
                        self.give(&mut telescope, projected)?;
                    }
                    self.parameter(&telescope)?
                }
            };
            let reads = self.reads_since(start);
            self.state.region.neutral_types.keep(neutral, after, reads);
            type_ = Some(after);
        }
        Ok(type_)
    }

    /// Compares what eliminates two values that wait on one head.
    fn compare_spines_of<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        match (left, right) {
            (Value::Neutral(left), Value::Neutral(right)) => self.compare_spines(left, right, mode),
            _ => Ok(self.equal_if(left == right)),
        }
    }

    /// Compares what eliminates two neutrals of one head, from the head
    /// outward.
    fn compare_spines<A: Difference<R::Unknown>>(
        &mut self,
        left: Neutral<R::Unknown>,
        right: Neutral<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        Ok(self.spines_compared(left, right, mode)?.0)
    }

    /// `compare_spines`, and whether the two spines are of one shape: of
    /// one head, with as many eliminations, each of one kind, a field or
    /// an address of one field, a call on as many arguments. A
    /// comparison that goes on past a pair apart goes on along a spine
    /// only where what is before is of one shape, and two spines of two
    /// shapes hold no pair beside their difference: their parts stand at
    /// no one place.
    fn spines_compared<A: Difference<R::Unknown>>(
        &mut self,
        left: Neutral<R::Unknown>,
        right: Neutral<R::Unknown>,
        mode: Mode,
    ) -> Answer<(Conversion<R::Unknown, A>, bool)> {
        if left == right {
            return Ok((Conversion::Equal, true));
        }
        let (left, right) = (
            self.state.region.neutrals[left.0],
            self.state.region.neutrals[right.0],
        );
        // What two `match`es wait on is compared as two values, so two
        // proofs are one whatever their heads; any other elimination is
        // of one head, compared from the head outward.
        let by_value = matches!(
            (left.elimination, right.elimination),
            (Some(Elimination::Match(_)), Some(Elimination::Match(_)))
                | (Some(Elimination::Take(..)), Some(Elimination::Take(..)))
        );
        let (before, shaped) = if by_value {
            let (left, right) = (
                left.eliminated().ok_or(Wrong::Malformed)?,
                right.eliminated().ok_or(Wrong::Malformed)?,
            );
            (self.compare(left, right, mode)?, true)
        } else {
            match (left.of, right.of) {
                // Two heads: one variable or one definition, as whoever
                // asks has seen, or two casts, compared by their parts.
                (None, None) => {
                    let heads = match (left.head, right.head) {
                        (Head::Member(one), Head::Member(other)) if one != other => {
                            self.compare(Value::Rigid(one), Value::Rigid(other), mode)?
                        }
                        (Head::Join(one, at), Head::Join(other, there)) if one != other => {
                            let node = self.state.region.closures[one.0];
                            if at != there
                                || !self
                                    .state
                                    .same_term(node, self.state.region.closures[other.0])
                            {
                                self.different()
                            } else {
                                let before = self.state.names_before(&self.work, node, at)?;
                                self.compare_matches(one, other, before, None, mode)?
                            }
                        }
                        (Head::Cast(one), Head::Cast(other)) if one != other => {
                            let mut answer = Conversion::Equal;
                            for (one, other) in self.cast_parts(one, other) {
                                let next = self.compare(one, other, mode)?;
                                answer = self.and(answer, next);
                                if answer.ends() {
                                    break;
                                }
                            }
                            answer
                        }
                        _ => Conversion::Equal,
                    };
                    let one = !heads.differs();
                    (heads, one)
                }
                (Some(left), Some(right)) => {
                    self.nested(|check| check.spines_compared(left, right, mode))?
                }
                _ => (self.different(), false),
            }
        };
        let shaped = shaped
            && match (left.elimination, right.elimination) {
                (None, None)
                | (Some(Elimination::Match(_)), Some(Elimination::Match(_)))
                | (Some(Elimination::Take(..)), Some(Elimination::Take(..))) => true,
                (Some(Elimination::Apply(one)), Some(Elimination::Apply(other))) => {
                    one.count == other.count
                }
                (Some(Elimination::Project(one)), Some(Elimination::Project(other)))
                | (Some(Elimination::Address(_, one)), Some(Elimination::Address(_, other))) => {
                    one == other
                }
                _ => false,
            };
        if before.ends() || (A::GOES_ON && !shaped && before.differs()) {
            return Ok((Self::nothing_beside(before, shaped), shaped));
        }
        let last = match (left.elimination, right.elimination) {
            (None, None) => Conversion::Equal,
            (Some(Elimination::Apply(given)), Some(Elimination::Apply(right))) => {
                // The arguments a definition is called on first are at
                // the binders it declares.
                let skipped = match (left.head, left.of) {
                    (Head::Definition(mention), Some(of))
                        if self.state.region.neutrals[of.0].of.is_none() =>
                    {
                        self.skipped_positions(mention.global(), given.count)?
                    }
                    _ => None,
                };
                self.compare_arguments(given, right, given.count, mode, skipped)?
            }
            (Some(Elimination::Match(closure)), Some(Elimination::Match(other))) => {
                let waited = left.eliminated().ok_or(Wrong::Malformed)?;
                self.compare_matches(closure, other, 0, Some(waited), mode)?
            }
            (Some(Elimination::Take(closure, stopped)), Some(Elimination::Take(other, at))) => {
                let waited = left.eliminated().ok_or(Wrong::Malformed)?;
                self.compare_takes((closure, stopped), (other, at), waited, mode)?
            }
            (Some(Elimination::Project(left)), Some(Elimination::Project(right))) => {
                self.equal_if(left == right)
            }
            // The type of the address of a field is that of the field of
            // the record at the address: the two addresses compare by it.
            (Some(Elimination::Address(_, left)), Some(Elimination::Address(_, right))) => {
                self.equal_if(left == right)
            }
            _ => self.different(),
        };
        let answer = self.and(before, last);
        Ok((Self::nothing_beside(answer, shaped), shaped))
    }

    /// The answer, holding no pair beside a difference where the two
    /// compared are not of one shape.
    fn nothing_beside<A: Difference<R::Unknown>>(
        answer: Conversion<R::Unknown, A>,
        shaped: bool,
    ) -> Conversion<R::Unknown, A> {
        match answer {
            Conversion::Apart(apart) if !shaped => Conversion::Apart(apart.holding(None)),
            answer => answer,
        }
    }

    /// Compares the first `count` arguments of two runs, but those at
    /// the positions `skipped` says are declared of a proposition: a
    /// proof given there is never computed.
    pub(crate) fn compare_arguments<A: Difference<R::Unknown>>(
        &mut self,
        left: Arguments,
        right: Arguments,
        count: u32,
        mode: Mode,
        skipped: Option<u32>,
    ) -> Answer<Conversion<R::Unknown, A>> {
        if left.count != right.count {
            return Ok(self.different());
        }
        let mut answer = Conversion::Equal;
        for position in 0..count {
            let [left, right] = self.argument_pair(left, right, position)?;
            if self.skips(skipped, position, [left, right]) {
                continue;
            }
            let next = self.compare(left, right, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    fn argument_pair(
        &self,
        left: Arguments,
        right: Arguments,
        position: u32,
    ) -> Answer<[Value<R::Unknown>; 2]> {
        let value = |arguments: Arguments| {
            self.state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)
        };
        Ok([value(left)?, value(right)?])
    }

    /// Compares the arguments of two calls of one rigid member; the last
    /// pair is left to the caller's loop.
    fn compare_calls<A: Difference<R::Unknown>>(
        &mut self,
        left: Arguments,
        right: Arguments,
        mode: Mode,
        skipped: Option<u32>,
    ) -> Answer<Next<R::Unknown, A>> {
        let Some(last) = left.count.checked_sub(1) else {
            return Ok(Next::Answer(self.equal_if(right.count == 0)));
        };
        let before = self.compare_arguments(left, right, last, mode, skipped)?;
        if before.ends() {
            return Ok(Next::Answer(before));
        }
        let [left, right] = self.argument_pair(left, right, last)?;
        if self.skips(skipped, last, [left, right]) {
            return Ok(Next::Answer(before));
        }
        Ok(Next::Pair {
            before,
            left,
            right,
            mode,
            keeps: false,
        })
    }

    /// Two values that wait on two heads, where each is a `match`, or a
    /// sequence stopped at one statement: compared as two of one head
    /// are, by what they wait on and by their terms. None for any other
    /// two.
    fn matches_alike<A: Difference<R::Unknown>>(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let (Value::Neutral(left), Value::Neutral(right)) = (left, right) else {
            return Ok(self.different());
        };
        let (left_node, right_node) = (
            self.state.region.neutrals[left.0],
            self.state.region.neutrals[right.0],
        );
        match (left_node.elimination, right_node.elimination) {
            (Some(Elimination::Match(_)), Some(Elimination::Match(_)))
            | (Some(Elimination::Take(..)), Some(Elimination::Take(..))) => {
                self.nested(|check| check.compare_spines(left, right, mode))
            }
            _ => Ok(self.different()),
        }
    }

    /// Two `match`es that wait are one where they are one term and agree
    /// on what the term reads of its environment, a variable read only
    /// through fields at those fields, and on the `inner` values that
    /// stand in front of that. `waited` is the value the left one waits
    /// on, where the two are `match`es: the scrutinee is then no part of
    /// what is read, and two `match`es of two terms, as two on two proofs
    /// are, are one where their motives and their branches are.
    ///
    /// Time: O(what the term reads), beside the walk of the term the
    /// first time it is asked (`reads.rs`).
    fn compare_matches<A: Difference<R::Unknown>>(
        &mut self,
        left: Closure,
        right: Closure,
        inner: u32,
        waited: Option<Value<R::Unknown>>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        if !self.state.same_term(left, right) {
            return match waited {
                Some(waited) => self.compare_arms(left, right, waited, mode),
                None => Ok(self.different()),
            };
        }
        let mut answer = Conversion::Equal;
        let reads = self.state.reads(&self.work, left, waited.is_some())?;
        let whole = match reads {
            Some(_) => inner,
            None => inner + self.state.free_range(&self.work, left),
        };
        for index in 0..whole {
            let left = self.state.lookup(left.environment, index)?;
            let right = self.state.lookup(right.environment, index)?;
            let next = self.compare(left, right, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
        }
        let (start, count) = reads.unwrap_or((0, 0));
        for entry in start..start + count {
            let (index, field) = self.state.region.read_entries[entry as usize];
            let mut one = self.state.lookup(left.environment, inner + index)?;
            let mut other = self.state.lookup(right.environment, inner + index)?;
            if field != crate::rules::reads::WHOLE && one != other {
                one = self.state.project(&self.work, one, field)?;
                other = self.state.project(&self.work, other, field)?;
            }
            let next = self.compare(one, other, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    /// Two sequences stopped at a statement that takes apart one value
    /// that waits. Of one term at one statement, they are one where what
    /// the term reads of their scopes is, the names bound before the
    /// statement among it. Of two terms, as two `match`es of two terms:
    /// one where their statements are for the same constructors, and the
    /// two sequences taken up at each of those constructors over the same
    /// new variables, and at one their branches leave to the default, are
    /// one. O(the branches) comparisons.
    fn compare_takes<A: Difference<R::Unknown>>(
        &mut self,
        (left, stopped): (Closure, u32),
        (right, at): (Closure, u32),
        waited: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let (one, other) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        if stopped == at && self.state.same_term(one, other) {
            // The names bound before the statement stand in front of
            // what the sequence reads of its scope.
            let before = self.state.names_before(&self.work, one, stopped)?;
            return self.compare_matches(left, right, before, None, mode);
        }
        let (constructor, mut others, default) = self.state.take_arms(&self.work, one, stopped)?;
        let (other_constructor, mut other_others, other_default) =
            self.state.take_arms(&self.work, other, at)?;
        others.sort_unstable();
        other_others.sort_unstable();
        if (constructor, &others, default) != (other_constructor, &other_others, other_default) {
            return Ok(self.different());
        }
        let Some(type_) = self.matched_type(waited)? else {
            return Ok(self.different());
        };
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(self.different());
        };
        let former = self.state.region.rigids[former.0];
        let constructors = self.state.constructor_mentions(&self.work, former.mention);
        let mut arms = vec![constructor];
        arms.extend(&others);
        // The default stands for every other constructor alike: one is
        // enough to take both up at.
        if default
            && let Some(left_out) =
                (0..constructors.len() as u32).find(|number| !arms.contains(number))
        {
            arms.push(left_out);
        }
        let mut answer = Conversion::Equal;
        for number in arms {
            let Some(&constructor) = constructors.get(number as usize) else {
                return Err(Wrong::Malformed);
            };
            let built = self.constructed(former, constructor, Environment::EMPTY)?;
            let one = self.state.eliminate_value(
                &self.work,
                built.value,
                Elimination::Take(left, stopped),
            )?;
            let other = self.state.eliminate_value(
                &self.work,
                built.value,
                Elimination::Take(right, at),
            )?;
            let next = self.compare(one, other, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    /// Two `match`es of two terms that wait on one value: one where they have
    /// branches for the same constructors, and their motives and their
    /// branches are one under the same new variables. O(the branches)
    /// comparisons.
    fn compare_arms<A: Difference<R::Unknown>>(
        &mut self,
        left: crate::rules::value::ClosureNode,
        right: crate::rules::value::ClosureNode,
        waited: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let (branches, default) = self.state.match_branches(&self.work, left)?;
        if (branches.clone(), default) != self.state.match_branches(&self.work, right)? {
            return Ok(self.different());
        }
        let Some(type_) = self.matched_type(waited)? else {
            return Ok(self.different());
        };
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(self.different());
        };
        let former = self.state.region.rigids[former.0];
        let constructors = self.state.constructor_mentions(&self.work, former.mention);
        let scrutinee = self.state.region.local(type_);
        let mut arms = vec![(Arm::Motive, vec![scrutinee])];
        for (number, fields) in branches {
            let Some(&constructor) = constructors.get(number as usize) else {
                return Err(Wrong::Malformed);
            };
            let mut variables = Vec::new();
            if let (Some(mut telescope), _) = self.fields_of(former, constructor)? {
                while telescope.given() < telescope.count() {
                    variables.push(self.bind(&mut telescope)?);
                }
            }
            if variables.len() != fields {
                return Err(Wrong::Malformed);
            }
            arms.push((Arm::Constructor(number), variables));
        }
        if default {
            arms.push((Arm::Default, Vec::new()));
        }
        let mut answer = Conversion::Equal;
        for (arm, variables) in arms {
            let one = self.state.enter_branch(&self.work, left, arm, &variables)?;
            let other = self
                .state
                .enter_branch(&self.work, right, arm, &variables)?;
            let next = self.compare(one, other, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    /// Two function types, or two tuple types: the same kind and count,
    /// each binder's mark and type under the same variables, then the
    /// results where they have one.
    fn compare_binders<A: Difference<R::Unknown>>(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        let (left_kind, count, left_result) = self.state.shape(&self.work, left)?;
        let (right_kind, right_count, right_result) = self.state.shape(&self.work, right)?;
        if count != right_count {
            return Ok(self.different());
        }
        // Two kinds that are stated, or that one unknown stands for,
        // are compared as they stand. Otherwise the parts are compared
        // first: a kind that waits may wait on what they solve.
        let kinds_after = match (left_kind, right_kind) {
            (Kinded::Is(left), Kinded::Is(right)) if left != right => {
                return Ok(self.different());
            }
            (left, right) => left != right,
        };
        let parts = self.compare_parts(left, right, count, left_result, right_result, mode, fit)?;
        if !kinds_after || parts.ends() {
            return Ok(parts);
        }
        let (left, right) = (self.kind_read(left), self.kind_read(right));
        let next = self.kinds_one(left, right)?;
        Ok(self.and(parts, next))
    }

    /// A question a comparison asks that answers yes or no, or waits on
    /// an unknown, as its answer: the pair of the turn blocked there.
    pub(crate) fn answer_of<A: Difference<R::Unknown>>(
        &mut self,
        answered: Result<bool, crate::rules::run::Refusal<R::Unknown>>,
    ) -> Answer<Conversion<R::Unknown, A>> {
        match answered {
            Ok(one) => Ok(self.equal_if(one)),
            Err(crate::rules::run::Refusal::Stuck(unknown)) => self.blocked_on(unknown),
            Err(
                crate::rules::run::Refusal::Wrong(wrong)
                | crate::rules::run::Refusal::Differs(wrong, _),
            ) => Err(wrong),
        }
    }

    /// Whether two kinds, each found or waited for, are one.
    pub(crate) fn kinds_one<A: Difference<R::Unknown>>(
        &mut self,
        left: Result<luminus_terms::Kind, crate::rules::run::Refusal<R::Unknown>>,
        right: Result<luminus_terms::Kind, crate::rules::run::Refusal<R::Unknown>>,
    ) -> Answer<Conversion<R::Unknown, A>> {
        match (left, right) {
            (
                Err(
                    crate::rules::run::Refusal::Wrong(wrong)
                    | crate::rules::run::Refusal::Differs(wrong, _),
                ),
                _,
            )
            | (
                _,
                Err(
                    crate::rules::run::Refusal::Wrong(wrong)
                    | crate::rules::run::Refusal::Differs(wrong, _),
                ),
            ) => Err(wrong),
            (Err(crate::rules::run::Refusal::Stuck(unknown)), _)
            | (_, Err(crate::rules::run::Refusal::Stuck(unknown))) => self.blocked_on(unknown),
            (Ok(left), Ok(right)) if left == right => Ok(Conversion::Equal),
            (Ok(_), Ok(_)) => Ok(self.different()),
        }
    }

    /// The binders and the results of two function types or tuple types
    /// of `count` binders each.
    #[expect(
        clippy::too_many_arguments,
        reason = "the two types and how they are compared"
    )]
    fn compare_parts<A: Difference<R::Unknown>>(
        &mut self,
        left: crate::rules::value::ClosureNode,
        right: crate::rules::value::ClosureNode,
        count: usize,
        left_result: Option<Term>,
        right_result: Option<Term>,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let left_frame = self.state.region.frame(left.environment, count);
        let right_frame = self.state.region.frame(right.environment, count);
        let (left_outside, right_outside) = (left.environment, right.environment);
        let inside = |frame, visible: usize| {
            let outside = if frame == left_frame {
                left_outside
            } else {
                right_outside
            };
            Environment::of(outside, frame, visible as u32)
        };
        let mut answer = Conversion::Equal;
        for position in 0..count {
            let left_binder = self.state.binder(&self.work, left, position)?;
            let right_binder = self.state.binder(&self.work, right, position)?;
            let left_type = self.state.evaluate(
                &self.work,
                left.instance,
                left_binder.type_,
                inside(left_frame, position),
            )?;
            let right_type = self.state.evaluate(
                &self.work,
                right.instance,
                right_binder.type_,
                inside(right_frame, position),
            )?;
            let next = self.compare(left_type, right_type, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let marks = self.marks_one(left_binder.mark, right_binder.mark, left_type);
            let next = self.answer_of(marks)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let local = self.state.region.local(left_type);
            for frame in [left_frame, right_frame] {
                let start = self.state.region.frames[frame.0].start;
                self.state.region.give(start + position as u32, local);
            }
        }
        let (left_result, right_result) = match (left_result, right_result) {
            (Some(left_result), Some(right_result)) => (left_result, right_result),
            (None, None) => return Ok(answer),
            _ => return Ok(self.different()),
        };
        let left_result = self.state.evaluate(
            &self.work,
            left.instance,
            left_result,
            inside(left_frame, count),
        )?;
        let right_result = self.state.evaluate(
            &self.work,
            right.instance,
            right_result,
            inside(right_frame, count),
        )?;
        let next = self.compare_towards(left_result, right_result, mode, fit)?;
        Ok(self.and(answer, next))
    }

    /// Two functions of one type are one where their bodies are, under the
    /// same variables.
    fn compare_functions<A: Difference<R::Unknown>>(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown, A>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        let (_, count, Some(left_body)) = self.state.shape(&self.work, left)? else {
            return Err(Wrong::Malformed);
        };
        let (_, right_count, Some(right_body)) = self.state.shape(&self.work, right)? else {
            return Err(Wrong::Malformed);
        };
        if count != right_count {
            return Ok(self.different());
        }
        let left_frame = self.state.region.frame(left.environment, count);
        let right_frame = self.state.region.frame(right.environment, count);
        for position in 0..count {
            let binder = self.state.binder(&self.work, left, position)?;
            let type_ = self.state.evaluate(
                &self.work,
                left.instance,
                binder.type_,
                Environment::of(left.environment, left_frame, position as u32),
            )?;
            let local = self.state.region.local(type_);
            for frame in [left_frame, right_frame] {
                let start = self.state.region.frames[frame.0].start;
                self.state.region.give(start + position as u32, local);
            }
        }
        let left_body = self.state.evaluate(
            &self.work,
            left.instance,
            left_body,
            Environment::of(left.environment, left_frame, count as u32),
        )?;
        let right_body = self.state.evaluate(
            &self.work,
            right.instance,
            right_body,
            Environment::of(right.environment, right_frame, count as u32),
        )?;
        self.compare(left_body, right_body, mode)
    }
}

/// Whether every value of a type is one value, read by the walk of a type
/// (`walk.rs`): a proposition, a token type, a record all of whose fields
/// are of such types, or a function type into one, which is one by eta. A
/// record met again inside its own fields has no value, and so not one.
pub(crate) struct OneValue;

impl<'s, R: Run<'s>> Property<'s, R> for OneValue {
    type Answer = bool;

    fn asked(&self) -> Asked {
        Asked::OneValue
    }

    fn assumed(&self) -> bool {
        true
    }

    fn cycle(&self) -> bool {
        false
    }

    fn leaf(
        &mut self,
        check: &mut Check<'s, R>,
        type_: Value<R::Unknown>,
        shape: Shape<R::Unknown>,
    ) -> Result<Option<bool>, Refusal<R::Unknown>> {
        if let Shape::Unknown(_) = shape {
            return Ok(Some(false));
        }
        if check.single_type(type_)? {
            return Ok(Some(true));
        }
        Ok(match shape {
            Shape::Function(_) | Shape::Tuple(_) => None,
            Shape::Former(_) if check.record(type_)?.is_some() => None,
            _ => Some(false),
        })
    }

    // The fields of a record, and the result of a function type.
    fn enters(&self, part: &WalkPart<R::Unknown>) -> bool {
        matches!(part.polarity, Polarity::Contained | Polarity::Positive)
    }

    fn join(&self, whole: bool, part: bool) -> bool {
        whole && part
    }

    fn settled(&self, answer: bool) -> bool {
        !answer
    }

    fn kept(&self, answer: bool) -> Option<Kept> {
        Some(Kept::Holds(answer))
    }

    fn unkept(&self, kept: Kept) -> Option<bool> {
        match kept {
            Kept::Holds(answer) => Some(answer),
            Kept::Class(_) | Kept::Built(_) => None,
        }
    }
}
