//! A term that a rule typed, the type a rule asks of a part, and who
//! writes the node of a rule.
//!
//! **Only a rule makes a typed term.** `Typed` has no public constructor.
//! A rule takes its parts as `Typed`, reads their types and their values
//! itself, writes its node and answers a `Typed`. So the node written,
//! the type of each part and the value of each part are each said once,
//! by the rule, and a driver can tell a rule nothing it did not answer.
//! This is the certified term of the LCF provers (Isabelle's `cterm`,
//! which `Thm.apply` makes from two `cterm`s), with two differences the
//! language asks for: the rules run with unknowns, and a typed term is
//! true where it was made, so it carries that place.
//!
//! **Where a typed term was made** (`Made`) is four things. The
//! environment it is read in: its value is found there, by
//! `Check::value`, where it is read, so no driver evaluates a part in the
//! wrong scope. The binders open in the writer: a name bound in front of
//! a statement since opens one more, and the rule that writes the node
//! raises the part over it (`Check::here`), so nobody has to remember to;
//! and the serial the builder gave the innermost of them, so a part made
//! in another scope at the same depth, whose variables name other
//! binders, or under a binder closed since, is refused where it is taken
//! (`in_its_scope`). The binders a walk taken up stands under are set
//! aside and still known by their serials (`TermBuilder::binder_serial`),
//! so the check holds there too: O(1), and O(the levels between) for a
//! binder set aside.
//! And what the count of uses holds of its walk: a part a driver walks
//! inside `Check::part`, as each driver walks every part, carries the
//! record of the events of its walk, and the rule that takes it places
//! the record where it stands, wherever and whenever the part was walked.
//! A part a rule made with no walk of its own is taken only in the
//! position it was made in, so a part made where nothing is counted
//! cannot stand where its uses count, nor the other way round. And the
//! refinement in force: what the branches around had learned is true of
//! it, and of its type, there alone, so a rule takes it only where that
//! refinement is in force, and an unknown is given it only where the
//! unknown was made under that refinement or one inside it.
//!
//! **Who writes.** The block in work is the check's: the writer of a
//! block with unknowns (`Writer`), which holds the builder of the block
//! and writes each node a rule makes. The constructors of terms are
//! reached from outside this crate only through the rules. A node a rule
//! is given may exist already, a term the driver of a finished term reads
//! (`Fresh`); one that does not is written. A rule says what a node
//! states that is a value it holds (the type of a statement, a motive,
//! the type of a hypothesis) through `Check::stated`, which writes it
//! back where the node is new and compares it with what the node states
//! where it exists.
//!
//! **The mark of a cell in the frame.** A local that holds the mark of a
//! cell of the frame, a `Frame` or a tuple with one in a field
//! (`known.rs`, `holds_frame`), is a `Typed` made with `Made::frame`. A
//! rule takes one only where its cell ends (`end_cell`) or where the
//! statement that opens what `cell` gave stands (`Check::take`). No
//! program can name a mark (`language/memory.md`, A local with an
//! address), so one given anywhere else is a part given in the wrong
//! place, a fault of whoever drives the rules (`Misplaced`). So a mark
//! never leaves the frame, and each path ends the cell once, and the
//! search for tokens never offers one elsewhere, as it offers a `Mask`. `Frame` has no instance of `NoMask`
//! too, so a value that holds a mark is no field and crosses to no thread
//! (`judgment.rs`). One flag is read for each part taken, O(1).
//!
//! Time and space: a typed term is a term, a value and its place, some
//! fifty bytes, held on the stack of the walk; taking a part is O(the
//! refinements in force), and raising it O(1).

use luminus_conversion::for_rules::ConvertingForRules;
use luminus_count::for_rules::CountingForRules;
use luminus_terms::{Form, Read, Term, TermBuilder, Unknown};
use luminus_work::for_rules::WorkForRules;

use crate::holds::Holding;
use crate::layer::Typing;
use crate::value::{Environment, Value};
use crate::waiting::Compared;
use crate::waiting::GoesOn;
use crate::waiting::Next;
use crate::waiting::Waiting;
use luminus_count::log::{Logged, Position};
use luminus_terms::Class;
use luminus_terms::Declaration;
use luminus_terms::Member;
use luminus_work::builder::Fresh;
use luminus_work::run::Refusal;
use luminus_work::run::Wrong;

/// What may not end a part holds, carried to the part that stands for it.
#[derive(Clone, Debug)]
pub struct HoldsWhat(Option<Box<Holding>>);

/// A term of the block in work that a rule typed, its type, and where it
/// was made. Only a rule makes one (the top of this module).
#[must_use]
pub struct Typed {
    pub(crate) term: Term,
    pub(crate) type_: Value,
    pub(crate) made: Made,
    /// Its value, once a rule asked it, with the count of drops of the
    /// region it was found at (`Check::value`). It is derived from the
    /// term and the environment, so it can only save work.
    pub(crate) value: std::cell::Cell<Option<(Value, u64)>>,
    /// What may not end its value holds, where it is a definition that
    /// holds some, or a call or a field of one: whoever takes it says
    /// where it stands (`holds.rs`). It is given where the part is made
    /// (`Check::typed`), and a part made of another moves it whole, so no
    /// rule sets it after and none can forget to.
    holding: Option<Box<Holding>>,
}

impl std::fmt::Debug for Typed {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Typed")
            .field("term", &self.term)
            .field("type_", &self.type_)
            .field("made", &self.made)
            .finish_non_exhaustive()
    }
}

/// Where a typed term is true.
#[derive(Clone, Copy, Debug)]
pub struct Made {
    /// The environment its term is read in.
    pub(crate) environment: Environment,
    /// The binders open in the writer.
    pub(crate) depth: luminus_terms::Depth,
    /// The position of the count of uses it was made in.
    pub(crate) position: Position,
    /// The events of its walk, where a driver walked it as a part
    /// (`Check::part`): the rule that takes it places them.
    pub(crate) logged: Option<Logged>,
    /// The check it was made in, which alone takes it.
    pub(crate) check: luminus_work::layer::Identity,
    /// Whether it is a local that holds the mark of a cell in the frame,
    /// which only `end_cell` and the statement that opens what `cell`
    /// gave take (`Check::take`).
    pub(crate) frame: bool,
    /// The refinement in force where it was made: what the branches
    /// around had learned is true of it, so it is taken only where that
    /// refinement is in force (`Check::take`).
    pub(crate) refined: Option<crate::value::Refinement>,
    /// The attempt it was made in (`Attempts`): what it names was taken
    /// back where that attempt was given up, so no rule takes it then.
    pub(crate) attempt: u32,
    /// The serial of the innermost binder of the scope it was made in,
    /// open or set aside, 0 at the outermost, since the builder numbers
    /// binders from 1: the scope its term is written in, which a rule
    /// takes it in only where that binder is at its level
    /// (`Check::take`).
    pub(crate) binder: u32,
}

/// Whether a part was walked where nothing is counted, so that it has
/// no events and may stand twice: its walk logged none.
fn stood_where_nothing_counts(made: &Made) -> bool {
    made.position == Position::Erased && made.logged.is_none_or(Logged::is_empty)
}

impl Typed {
    /// The attempt the part was made in (`Attempts`). O(1).
    #[must_use]
    pub fn attempt(&self) -> u32 {
        self.made.attempt
    }

    /// The refinement in force where the part was made. O(1).
    #[must_use]
    pub fn refined(&self) -> Option<crate::value::Refinement> {
        self.made.refined
    }

    /// The environment the part was made in. O(1).
    #[must_use]
    pub fn environment(&self) -> crate::value::Environment {
        self.made.environment
    }

    /// Whether the part carries events of its walk no rule placed yet.
    /// O(1).
    #[must_use]
    pub fn carries_events(&self) -> bool {
        self.made.logged.is_some_and(|logged| !logged.is_empty())
    }

    /// Its type.
    #[must_use]
    pub fn type_(&self) -> Value {
        self.type_
    }

    /// The binders open in the writer where it was made.
    pub fn depth(&self) -> luminus_terms::Depth {
        self.made.depth
    }

    /// Its term, to read. A term alone is no part of any rule.
    #[must_use]
    pub fn term(&self) -> Term {
        self.term
    }

    /// What may not end its value holds (`holds.rs`).
    pub fn holding(&self) -> Option<&Holding> {
        self.holding.as_deref()
    }

    /// What may not end it holds, for the term of a walk that waits and
    /// stands for it (`holding_as`).
    #[must_use]
    pub fn holds_what(&self) -> HoldsWhat {
        HoldsWhat(self.holding.clone())
    }

    /// The term of a walk that waits, which stands for a part: it holds
    /// what may not end as the part does, which the walk taken up gives
    /// as its solution (`luminus_checker`, `walk/meetings.rs`).
    pub fn holding_as(mut self, holds: HoldsWhat) -> Self {
        // What it held stays: a holding is joined, never dropped.
        let held = [self.holding.take(), holds.0].into_iter().flatten();
        self.holding = Holding::joined(held.map(|held| *held).collect());
        self
    }

    /// The part, where a rule may take it anywhere: its walk has a
    /// record of its own (`Check::part`), or logged nothing. A part a
    /// rule made in a counted position with no walk of its own is given
    /// back: its events stand where it was made.
    ///
    /// # Errors
    ///
    /// The part, where it may stand only where it was made.
    pub fn standing_anywhere(self) -> Result<Self, Self> {
        if self.made.logged.is_none() && self.made.position != Position::Erased {
            return Err(self);
        }
        Ok(self)
    }

    /// The unknown that stands for a part whose walk waits, holding what
    /// that part will hold (`holds.rs`, `Pending`).
    pub fn standing_for_walk(mut self, unknown: Unknown) -> Self {
        self.holding = Some(Holding::of_walk(unknown));
        self
    }

    /// What it holds, taken to be given to the part a rule makes of it,
    /// or to the name it is bound to.
    pub fn holding_taken(&mut self) -> Option<Box<Holding>> {
        self.holding.take()
    }
}

/// A part whose type differs from the one asked of it (`Check::checked`):
/// given back whole with the type asked, for whoever may cast between
/// the two types, and a mismatch of the two for any other.
#[must_use]
pub struct Mismatched(pub Typed, pub Value);

/// A part at the type asked, or given back where its type differs.
pub type Checked = Result<Typed, Mismatched>;

impl From<Mismatched> for Refusal {
    fn from(Mismatched(part, expected): Mismatched) -> Self {
        Refusal::Differs(
            Wrong::Mismatch,
            luminus_work::run::Differ {
                found: part.type_,
                expected,
            },
        )
    }
}

/// What the rule of a part found where a type is asked answers: the part
/// at the type or given back, or that its comparison waits.
pub type Checking<'s> = Next<CheckedWaits>;

/// Where the rule of a part found where a type is asked stopped at a
/// comparison that is blocked: the part, and the type asked.
pub struct CheckedWaits {
    found: Typed,
    expected: Expected,
}

impl CheckedWaits {
    /// The part, at the type asked: true where the comparison held, so
    /// made under the refinement in force there.
    fn at_type(self, check: &Typing<'_>) -> Typed {
        let Self { found, expected } = self;
        Typed {
            term: found.term,
            type_: expected.type_,
            made: Made {
                refined: check.refinement(),
                attempt: check.attempt_now(),
                ..found.made
            },
            value: found.value,
            holding: found.holding,
        }
    }
}

impl GoesOn for CheckedWaits {
    type Step = Checked;

    fn go_on<'s>(self, check: &mut Typing<'s>) -> Result<Checked, Refusal> {
        Ok(Ok(self.at_type(check)))
    }

    /// Two types found apart once the driver answered: the part given
    /// back, as where they are apart at once.
    fn refused<'s>(self, _: &mut Typing<'s>, refusal: Refusal) -> Result<Checked, Refusal> {
        match refusal {
            refusal if refusal.is_mismatch() => {
                Ok(Err(Mismatched(self.found, self.expected.type_)))
            }
            refusal => Err(refusal),
        }
    }
}

impl crate::waiting::sealed::Sealed for CheckedWaits {}

/// The type a rule asks a part at. Only a rule makes one, so a driver
/// hands down the type the rule wanted there and no other. It holds the
/// attempt it was made in, as a part does: a rule that takes it reads
/// its type through `Check::asked_at`, which refuses one made in an
/// attempt given up, whose type was taken back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expected {
    type_: Value,
    attempt: u32,
}

impl Expected {
    /// The type a rule asks a part at, made in the attempt of that
    /// serial (`Attempts`).
    pub fn made(type_: Value, attempt: u32) -> Self {
        Self { type_, attempt }
    }

    /// The type.
    #[must_use]
    pub fn type_(&self) -> Value {
        self.type_
    }
}

impl<'s> Typing<'s> {
    /// A value a node states: the type of a number or of a list, of a
    /// statement, of a hypothesis, a motive. Where the rule writes its
    /// node it is written back (`Check::write_back`); where it reads one,
    /// it is the term the node states there, which `slot` reads, and the
    /// driver read the value from that term.
    ///
    /// # Errors
    ///
    /// `Malformed` where the node read states no such term, and what
    /// writing the value back refuses.
    pub(crate) fn stated(
        &mut self,
        node: Fresh,
        value: Value,
        type_: Value,
        slot: impl FnOnce(Form<'_, Unknown>) -> Option<Term>,
    ) -> Result<Term, Refusal> {
        match Self::existing(node) {
            Some((term, _)) => Ok(slot(self.work().form(term)).ok_or(Wrong::Malformed)?),
            None => self.write_back(value, type_, &[]),
        }
    }

    /// The term and the environment of a node that exists, as the
    /// driver of a finished term read it; none for a node to write.
    pub(crate) fn existing(node: Fresh) -> Option<(Term, Environment)> {
        node.existing()
    }

    /// A value a node states, written back as a term of the scope now
    /// where the work is the writer (`Check::stated_value`). A frozen
    /// block, whose every node is read, writes none.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses, and `Malformed` for a frozen
    /// block. `naming` holds locals the rule bound whose binders whoever
    /// runs the rules has not brought into its scope yet, each with the
    /// level of its binder.
    pub(crate) fn write_back(
        &mut self,
        value: Value,
        type_: Value,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Term, Refusal> {
        let term = self.stated_value(value, type_, naming)?;
        self.levels_of_written(term, naming);
        Ok(term)
    }

    /// Reads a term a rule wrote back for the facts about levels its
    /// typing asks, where the check keeps them: the rule computed the
    /// value and typed no term, and the mentions quote wrote are read at
    /// sites of their own, whose levels are what the typing of the term
    /// asks of them. Read aside: what the reading made and logged is
    /// taken back, and the facts stay. A term whose reading waits or is
    /// refused keeps none. O(the term).
    fn levels_of_written(
        &mut self,
        term: Term,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) {
        if !self.keeps_facts() {
            return;
        }
        let Ok(environment) = self.environment_naming(naming) else {
            return;
        };
        let trial = self.checkpoint();
        let read = self.read_at(term, environment, crate::entries::ReadAs::Inferred, false);
        match read {
            Ok(_) => self.rollback_keeping_levels(trial),
            Err(_) => self.rollback(trial),
        }
    }

    /// The node of a term the driver of a finished term reads.
    pub(crate) fn read_node(term: Term, environment: Environment) -> Fresh {
        Fresh::read(term, environment)
    }

    /// The type a rule asks a part at, made here.
    pub(crate) fn expected(&self, type_: Value) -> Expected {
        Expected::made(type_, self.attempt_now())
    }

    /// The type a part is asked at, as a rule takes it from its driver.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was made in an attempt given up.
    pub(crate) fn asked_at(&self, expected: Expected) -> Result<Value, Wrong> {
        self.alive(expected.attempt)?;
        Ok(expected.type_)
    }

    /// A typed term a rule answers: its node, written or read, of a type,
    /// standing where the node does, and what its value holds that may
    /// not end (`holds.rs`), which the rule says as it makes the part.
    pub(crate) fn typed(
        &mut self,
        node: Fresh,
        type_: Value,
        holding: Option<Box<Holding>>,
        make: impl FnOnce(&mut TermBuilder<'_>) -> Term,
    ) -> Typed {
        let writing = self.work_mut();
        let environment = writing.environment(node);
        let term = writing.write(node, make);
        let depth = writing.depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.position(),
                logged: None,
                check: self.identity(),
                frame: false,
                refined: self.refinement(),
                attempt: self.attempt_now(),
                binder: self.innermost_binder(),
            },
            value: std::cell::Cell::new(None),
            holding,
        }
    }

    /// A part a rule takes: it was walked in the position the rule
    /// entered for it, or apart, and then its events are placed here.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was walked in another position.
    pub(crate) fn take(&mut self, part: &Typed) -> Result<(), Wrong> {
        self.take_frame(part, false)
    }

    /// A part a rule takes as `take` does, where `takes_frame` says
    /// whether the rule is one that takes the mark of a cell: `end_cell`
    /// at its mark, or a statement that opens a value (`Made::frame`).
    ///
    /// # Errors
    ///
    /// As `take`, and `Misplaced` for a part that holds a mark taken by
    /// a rule that takes none.
    pub(crate) fn take_frame(&mut self, part: &Typed, takes_frame: bool) -> Result<(), Wrong> {
        self.take_place_frame(part, takes_frame)?;
        // What may not end it holds stands where it is taken.
        self.part_holds_taken(part)
    }

    /// A part a rule takes to read a field of it or to call it, which
    /// gives what it holds that may not end to what the rule makes
    /// (`holds.rs`).
    pub(crate) fn take_passing(&mut self, part: &Typed) -> Result<Option<Box<Holding>>, Wrong> {
        self.take_place(part)?;
        Ok(part.holding.clone())
    }

    pub(crate) fn take_place(&mut self, part: &Typed) -> Result<(), Wrong> {
        self.take_place_frame(part, false)
    }

    fn take_place_frame(&mut self, part: &Typed, takes_frame: bool) -> Result<(), Wrong> {
        if part.made.check != self.identity() {
            return Err(Wrong::Misplaced);
        }
        self.alive(part.made.attempt)?;
        // What a branch learned holds of a part made under it, and only
        // where the branch's refinement is in force.
        if !self.in_force(part.made.refined) {
            return Err(Wrong::Misplaced);
        }
        // A part is written in the scope it was made in, and only there
        // do its variables name the binders they named.
        if !self.in_its_scope(part) {
            return Err(Wrong::Misplaced);
        }
        // The mark of a cell in the frame is taken where its cell ends, or
        // where what `cell` gave is opened: nothing else holds one, and no
        // program names one.
        if part.made.frame && !takes_frame {
            return Err(Wrong::Misplaced);
        }
        match part.made.logged {
            Some(logged) => self.stands(logged),
            None if part.made.position != self.position() => {
                return Err(Wrong::Misplaced);
            }
            None => {}
        }
        Ok(())
    }

    /// The value of a typed term, in the environment it was made in. A
    /// suspension: O(1), and the term is evaluated where the value is
    /// opened.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn value(&mut self, typed: &Typed) -> Result<Value, Wrong> {
        let now = self.state().region().dropped();
        let root = self.state().root();
        if let Some((value, found)) = typed.value.get() {
            // A value is still the one kept where nothing was dropped
            // since, and a suspension where its node is still the closure
            // of the term.
            let kept = found == now
                || matches!(value, Value::Suspended(suspended)
                if self.state().region().still(suspended).is_some_and(|node| {
                    let closure = node.closure();
                    closure.term() == typed.term
                        && closure.environment() == typed.made.environment
                        && closure.instance() == root
                }));
            if kept {
                return Ok(value);
            }
        }
        let value = self.evaluating(|machine, work| {
            machine.argument(work, root, typed.term, typed.made.environment)
        })?;
        typed.value.set(Some((value, now)));
        Ok(value)
    }

    /// The term of a part as it stands under the binders open now, for
    /// the node of the rule that takes it. O(1).
    pub(crate) fn here(&mut self, typed: &Typed) -> Term {
        let (term, made) = self.work_mut().raise(typed.term, typed.made.depth);
        if let Some(unknown) = made {
            self.give_part(unknown, typed.term, typed.type_, typed.made.environment);
            self.made_as(unknown, luminus_work::entries::MadeAs::Raised);
        }
        term
    }

    /// Places the record of a part here, inside the position a rule
    /// entered for it, where the rule leaves the position before it
    /// gives the part on: whoever takes it later places nothing. O(1).
    pub(crate) fn stands_inside(&mut self, part: &Typed) {
        if let Some(logged) = part.made.logged {
            self.stands(logged);
        }
    }

    /// A part a walk taken up gives, inside `resume`: it stands where the
    /// walk stood, so the events of a part the walk kept from before,
    /// walked apart, are placed here. The answer has none left to place,
    /// and is written as the solution of its unknown (`fill_unknown`).
    /// O(1).
    pub fn taken_up(&mut self, mut part: Typed) -> Typed {
        if let Some(logged) = part.made.logged.take() {
            self.stands(logged);
        }
        part
    }

    /// Gives up a part that no rule takes: the events of its walk apart
    /// stand nowhere, and its uses are spent on no path (`spent`). What
    /// else the walk did stays: an unknown it made is one of its
    /// statement, solved by a stage or said open where the statement
    /// ends, as any other. A part walked in place has no events to give
    /// up. O(the locals the walk used and their uses).
    pub fn given_up(&mut self, part: Typed) {
        if let Some(logged) = part.made.logged {
            self.placed_nowhere(logged);
        }
    }

    /// The rule of a type that stands as the type expected: a term typed
    /// whose type is a sort is a type a rule may ask a part at.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown its type waits on.
    pub fn as_expected(&mut self, type_: &Typed) -> Result<Expected, Refusal> {
        self.is_sort(type_.type_())?;
        let type_ = self.value(type_)?;
        Ok(self.expected(type_))
    }

    /// The rule of a term found where a type is asked: the two fit, and
    /// a type belongs to a marked sort by its class. A rule of one step:
    /// the term at the type asked, or the term given back where the two
    /// types differ, for whoever may cast between them; where the
    /// comparison is blocked, that it waits (`Next::Waits`), the term
    /// held, and the rule goes on once the driver solved what it could
    /// from the pairs (`Waiting::answered`): so no run that can wait has
    /// a rule that refuses there.
    ///
    /// # Errors
    ///
    /// What the comparison refuses other than a mismatch.
    pub fn checked(&mut self, found: Typed, expected: Expected) -> Result<Checking<'s>, Refusal> {
        self.alive(found.made.attempt)?;
        let asked = self.asked_at(expected)?;
        let waits = CheckedWaits { found, expected };
        if waits.found.type_ == asked {
            return Ok(Next::Step(Ok(waits.at_type(self))));
        }
        let compared = self.has_type_or_waits(waits.found.type_, asked, |check| {
            check.value(&waits.found).map_err(Refusal::from)
        });
        match compared {
            Ok(Compared::Holds) => Ok(Next::Step(Ok(waits.at_type(self)))),
            Ok(Compared::Waits(blocked, comparison)) => Ok(Next::Waits(Box::new(Waiting::new(
                waits, blocked, comparison,
            )))),
            Err(refusal) if refusal.is_mismatch() => {
                let expected = waits.expected.type_;
                Ok(Next::Step(Err(Mismatched(waits.found, expected))))
            }
            Err(refusal) => Err(refusal),
        }
    }

    /// A second typed term of a part that stood where nothing is
    /// counted: it has no events, so it may stand twice.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was walked where its uses count.
    pub fn again(&self, typed: &Typed) -> Result<Typed, Wrong> {
        if !stood_where_nothing_counts(&typed.made) {
            return Err(Wrong::Misplaced);
        }
        Ok(Typed {
            term: typed.term,
            type_: typed.type_,
            made: typed.made,
            value: std::cell::Cell::new(typed.value.get()),
            holding: typed.holding.clone(),
        })
    }

    /// A part a rule took, handed back to a part of the rule that makes
    /// the use the rule made of it: the scrutinee, to the default branch
    /// of a `match`. Its term is the one the rule wrote, under the binders
    /// open now. What it held stood where the rule took it. It logs no
    /// event of its own, so it is a walk apart of none, taken where the
    /// branch puts it: as the value of the binding of a name, a row there
    /// that names the scrutinee.
    pub(crate) fn given_back(
        &mut self,
        term: Term,
        type_: Value,
        environment: Environment,
    ) -> Typed {
        let mut part = self.part_now(term, type_, environment);
        part.made.logged = Some(Logged::NOTHING);
        part
    }

    /// The serial of the innermost binder of the scope the writer stands
    /// in, open or set aside (`TermBuilder::binder_serial`); 0 at the
    /// outermost. O(1) beside the levels set aside it walks.
    pub(crate) fn innermost_binder(&self) -> u32 {
        self.work()
            .depth()
            .innermost()
            .and_then(|level| self.work().binder_serial(level))
            .unwrap_or(0)
    }

    /// Whether a part stands in the scope it was made in: its term names
    /// no binder, or the binder that was innermost where it was made is
    /// at its level in the scope now, open or set aside. Binders nest, so
    /// the ones outside it are those of the part's scope too. A part made
    /// under a binder closed since, or at a level past the scope now, is
    /// not. O(1) beside the levels set aside it walks.
    pub(crate) fn in_its_scope(&self, part: &Typed) -> bool {
        if self.work().is_closed(part.term) {
            return true;
        }
        let Some(level) = part.made.depth.innermost() else {
            return true;
        };
        self.work().binder_serial(level) == Some(part.made.binder)
    }

    /// A part of a term a rule wrote under the binders open now, read in
    /// an environment, which holds nothing that may not end: no mention
    /// of a definition stands in it as a part.
    pub(crate) fn part_now(&mut self, term: Term, type_: Value, environment: Environment) -> Typed {
        let depth = self.work().depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.position(),
                logged: None,
                check: self.identity(),
                frame: false,
                refined: self.refinement(),
                attempt: self.attempt_now(),
                binder: self.innermost_binder(),
            },
            value: std::cell::Cell::new(None),
            holding: None,
        }
    }
}

impl<'s> Typing<'s> {
    /// Declares a member ahead of its body, of a type a rule typed.
    pub(crate) fn write_declared(&mut self, member: Member, type_: &Typed) {
        self.work_mut().builder.declare_ahead(member, type_.term);
    }

    /// The body of a member declared ahead, a term a rule typed; or the
    /// new body of a definition, at its type (`TermBuilder::rewrite_body`).
    pub(crate) fn write_defined(&mut self, member: Member, body: &Typed) {
        match self.work().builder.declaration(member) {
            Some(Declaration::Declared { type_ }) => {
                self.work_mut().builder.define(member, type_, body.term)
            }
            _ => self.work_mut().builder.rewrite_body(member, body.term),
        }
    }

    /// A member declared with no body, of a type a rule typed, held as a
    /// mark says, with the polarity of each binder and the binder of its
    /// depth where it is a former.
    pub(crate) fn write_external(
        &mut self,
        member: Member,
        type_: &Typed,
        mark: Option<Class>,
        variadic: Option<u32>,
        (polarities, depth): (luminus_terms::Polarities, Option<u8>),
    ) {
        self.work_mut()
            .builder
            .external_held(member, type_.term, mark, variadic, polarities, depth);
    }

    /// A former, of a type a rule typed, with `parameters` parameters
    /// and the bytes of the tag an attribute fixes.
    pub(crate) fn write_former(
        &mut self,
        member: Member,
        type_: &Typed,
        parameters: u32,
        tag: Option<luminus_terms::TagWidth>,
    ) {
        self.work_mut()
            .builder
            .former(member, type_.term, parameters, tag);
    }

    /// A constructor of a former, of a type a rule typed.
    pub(crate) fn write_constructor(&mut self, member: Member, former: Member, type_: &Typed) {
        self.work_mut()
            .builder
            .constructor(member, former, type_.term);
    }
}

impl<'s> Typing<'s> {
    /// A value that is a type, as the type a rule asks a part at: a goal.
    ///
    /// # Errors
    ///
    /// `NotAType` where the type of the value is no sort.
    pub fn as_type(&mut self, value: Value) -> Result<Expected, Refusal> {
        let forced = self.force(value)?;
        // A function type, a tuple type or a row is a type by its form,
        // and is not written back to be read so.
        if !matches!(
            forced,
            Value::FunctionType(_) | Value::TupleType(_) | Value::Over(_)
        ) {
            let type_ = self.type_of_value(forced)?.ok_or(Wrong::NotAType)?;
            self.is_sort(type_)?;
        }
        Ok(self.expected(value))
    }
}
