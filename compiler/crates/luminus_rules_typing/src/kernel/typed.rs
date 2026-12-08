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
//! The fields of `Typed` and of `Made`, and so their struct literal, are
//! private to this module: below `pub`, Rust restricts an item only to a
//! module that holds it. Each way a rule makes or changes a typed term
//! is a function here that says which rule it is for, and the rest of
//! the crate reads a part through accessors that make nothing.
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
//! **The class of a part** is that of its term (`luminus_terms`,
//! `inferable.rs`): a `Typed<Inferable>` is a part whose type the rules
//! find from its term, which a rule takes where it infers. Only this crate
//! says a part is of that class: by reading its term (`Check::inferred`),
//! or where its rule read a term of that class (`Check::infer`). A rule
//! whose part comes by the step any part answers reads the class where it
//! writes the part (`Check::here_inferred`).
//!
//! Time and space: a typed term is a term, a value and its place, some
//! fifty bytes, held on the stack of the walk; taking a part is O(the
//! refinements in force), raising it O(1), and reading its class O(the
//! statements down the results of its sequences).

use crate::kernel::entries::OpenEntriesForRules;
use crate::kernel::readback::writes::WritesForRules;
use crate::kernel::types::TypesForRules;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::ConversionReads;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::rules_only::EntriesForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::{Checkable, Form, Inferable, Read, Term, TermBuilder, Unknown};

use crate::kernel::layer::Typing;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Next;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::termination::holds::Holding;
use crate::value::{Environment, Value};
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_use_count::log::{Logged, Position};
use luminus_terms::Class;
use luminus_terms::Declaration;
use luminus_terms::Member;

/// What may not end a part holds, carried to the part that stands for it.
#[derive(Clone, Debug)]
pub struct HoldsWhat(Option<Box<Holding>>);

/// A term of the block in work that a rule typed, its type, and where it
/// was made. Only a rule makes one (the top of this module). Its class is
/// that of its term (`luminus_terms`, `inferable.rs`): a `Typed<Inferable>`
/// is a part whose type the rules find from its term, which a rule takes
/// where it infers, as the function of a call; only the rules make one
/// (`Check::inferred`, and `Check::with_its_type` of the writer).
#[must_use]
pub struct Typed<C = Term> {
    term: C,
    type_: Value,
    made: Made,
    /// Its value, once a rule asked it, with the count of drops of the
    /// region it was found at (`Check::value`). It is derived from the
    /// term and the environment, so it can only save work.
    value: std::cell::Cell<Option<(Value, u64)>>,
    /// What may not end its value holds, where it is a definition that
    /// holds some, or a call or a field of one: whoever takes it says
    /// where it stands (`holds.rs`). It is given where the part is made
    /// (`Check::typed`), and a part made of another moves it whole, so no
    /// rule sets it after and none can forget to.
    holding: Option<Box<Holding>>,
}

impl<C: std::fmt::Debug> std::fmt::Debug for Typed<C> {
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
struct Made {
    /// The environment its term is read in.
    environment: Environment,
    /// The binders open in the writer.
    depth: luminus_terms::Depth,
    /// The position of the count of uses it was made in.
    position: Position,
    /// The events of its walk, where a driver walked it as a part
    /// (`Check::part`): the rule that takes it places them.
    logged: Option<Logged>,
    /// The check it was made in, which alone takes it.
    check: luminus_rules_block_in_work::kept::Identity,
    /// Whether it is a local that holds the mark of a cell in the frame,
    /// which only `end_cell` and the statement that opens what `cell`
    /// gave take (`Check::take`).
    frame: bool,
    /// The refinement in force where it was made: what the branches
    /// around had learned is true of it, so it is taken only where that
    /// refinement is in force (`Check::take`).
    refined: Option<crate::value::Refinement>,
    /// The attempt it was made in (`Attempts`): what it names was taken
    /// back where that attempt was given up, so no rule takes it then.
    attempt: u32,
    /// The serial of the innermost binder of the scope it was made in,
    /// open or set aside, 0 at the outermost, since the builder numbers
    /// binders from 1: the scope its term is written in, which a rule
    /// takes it in only where that binder is at its level
    /// (`Check::take`).
    binder: u32,
}

/// Whether a part was walked where nothing is counted, so that it has
/// no events and may stand twice: its walk logged none.
fn stood_where_nothing_counts(made: &Made) -> bool {
    made.position == Position::Erased && made.logged.is_none_or(Logged::is_empty)
}

impl<C: Checkable> Typed<C> {
    /// The attempt the part was made in (`Attempts`). O(1).
    #[must_use]
    #[inline]
    pub fn attempt(&self) -> u32 {
        self.made.attempt
    }

    /// The refinement in force where the part was made. O(1).
    #[must_use]
    #[inline]
    pub fn refined(&self) -> Option<crate::value::Refinement> {
        self.made.refined
    }

    /// The environment the part was made in. O(1).
    #[must_use]
    #[inline]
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
    #[inline]
    pub fn type_(&self) -> Value {
        self.type_
    }

    /// The binders open in the writer where it was made.
    #[inline]
    pub fn depth(&self) -> luminus_terms::Depth {
        self.made.depth
    }

    /// Its term, to read. A term alone is no part of any rule.
    #[must_use]
    #[inline]
    pub fn term(&self) -> C {
        self.term
    }

    /// The same part with a term of another class: the same term, which
    /// only this crate says is of that class.
    pub(crate) fn with_class<D: Checkable>(self, term: D) -> Typed<D> {
        debug_assert!(term.into() == self.term.into(), "a part keeps its term");
        Typed {
            term,
            type_: self.type_,
            made: self.made,
            value: self.value,
            holding: self.holding,
        }
    }

    /// What may not end its value holds (`holds.rs`).
    pub(crate) fn holding(&self) -> Option<&Holding> {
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
    /// as its solution (`luminus_checker`, `meetings.rs`).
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

    /// The part, as the rule of a local (`Check::variable`) answers it
    /// where the local holds the mark of a cell in the frame
    /// (`Made::frame`): from then on only `end_cell` and the statement
    /// that opens what `cell` gave take it. It only adds a restriction.
    pub(crate) fn holding_a_mark(mut self) -> Self {
        self.made.frame = true;
        self
    }

    /// The part, as the bracket of a part walked apart (`Check::part`)
    /// gives it on: it carries the record of the events of its walk,
    /// which the rule that takes it places. A record it carried before
    /// stood inside the walk (`carried_stands`).
    pub(in crate::kernel) fn walked_apart(mut self, logged: Option<Logged>) -> Self {
        debug_assert!(
            self.made.logged.is_none(),
            "a record stands before another is given"
        );
        self.made.logged = logged;
        self
    }
}

/// What a part offers the layers above typing and no one else: what it
/// holds that may not end leaves it only to the part or the name a rule
/// makes of it (`Typed::holding`).
pub trait TypedForRules {
    /// The unknown that stands for a part whose walk waits, holding what
    /// that part will hold (`holds.rs`, `Pending`).
    #[must_use]
    fn standing_for_walk(self, unknown: Unknown) -> Self;
    /// What it holds, taken to be given to the part a rule makes of it,
    /// or to the name it is bound to.
    fn holding_taken(&mut self) -> Option<Box<Holding>>;
}

/// What the view of typing does with a part, for the layers above
/// typing and no one else: `luminus_rules` does not re-export it.
pub trait TypedPartsForRules<'s> {
    /// A part a rule takes: it was walked in the position the rule
    /// entered for it, or apart, and then its events are placed here.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was walked in another position.
    fn take<C: Checkable>(&mut self, part: &Typed<C>) -> Result<(), Wrong>;

    /// The term of a part as it stands under the binders open now, for
    /// the node of the rule that takes it, of the part's class. O(1).
    fn here<C: Checkable>(&mut self, typed: &Typed<C>) -> C;

    /// The part as one whose type the rules find, where its term is of
    /// that class (`luminus_terms`, `inferable.rs`), to give where a rule
    /// infers; given back where it only checks, to be bound with its
    /// type (`Check::with_its_type`). O(the statements of the sequences
    /// down its results).
    ///
    /// # Errors
    ///
    /// The part, where it only checks.
    fn inferred(&self, part: Typed) -> Result<Typed<Inferable>, Typed>;

    /// Places the record of a part here, inside the position a rule
    /// entered for it, where the rule leaves the position before it
    /// gives the part on: whoever takes it later places nothing. O(1).
    fn stands_inside<C: Checkable>(&mut self, part: &Typed<C>);

    /// Declares a member ahead of its body, of a type a rule typed.
    fn write_declared(&mut self, member: Member, type_: &Typed);

    /// The body of a member declared ahead, a term a rule typed; or the
    /// new body of a definition, at its type (`TermBuilder::rewrite_body`).
    /// A body that is a call of the static cell makes the member a cell
    /// of static memory (`language/values.md`, `memory.static`): its name
    /// is its address and does not unfold to the call, so each definition
    /// is a cell of its own. Only the whole value of a definition at the
    /// top level is one: the count refuses a mention of the static cell
    /// anywhere else (`static_mentioned`).
    fn write_defined(&mut self, member: Member, body: &Typed);

    /// A member declared with no body, of a type a rule typed, held as a
    /// mark says, with the polarity of each binder and the binder of its
    /// depth where it is a former, and whether it is a machine operation
    /// on values.
    fn write_external(
        &mut self,
        member: Member,
        type_: &Typed,
        mark: Option<Class>,
        variadic: Option<u32>,
        stated: (luminus_terms::Polarities, Option<u8>, bool),
    );
}

impl<'s> TypedPartsForRules<'s> for Typing<'_, 's> {
    fn take<C: Checkable>(&mut self, part: &Typed<C>) -> Result<(), Wrong> {
        self.take_frame(part, false)
    }

    fn here<C: Checkable>(&mut self, typed: &Typed<C>) -> C {
        self.raised_from(typed.term, typed)
    }

    // tidy(decides inferable): the one reader of the class of a part, for the rule that binds it
    // with its type where it only checks (`Check::with_its_type`)
    fn inferred(&self, part: Typed) -> Result<Typed<Inferable>, Typed> {
        match self.writer.inferable(part.term) {
            Ok(term) => Ok(part.with_class(term)),
            Err(_) => Err(part),
        }
    }

    fn stands_inside<C: Checkable>(&mut self, part: &Typed<C>) {
        if let Some(logged) = part.made.logged {
            self.count_kept_mut().stands(logged);
        }
    }

    fn write_declared(&mut self, member: Member, type_: &Typed) {
        self.writer.builder.declare_ahead(member, type_.term);
    }

    fn write_defined(&mut self, member: Member, body: &Typed) {
        // Read only where a mention of the static cell stood at the value
        // of a definition of the statement.
        let static_cell = self.count_kept().static_at_value()
            && match self.value(body) {
                Ok(value) => matches!(self.converting().static_called(value), Ok(Some(_))),
                Err(_) => false,
            };
        match self.writer.builder.declaration(member) {
            Some(Declaration::Declared { type_ }) if static_cell => self
                .writer
                .builder
                .define_static_cell(member, type_, body.term),
            Some(Declaration::Declared { type_ }) => {
                self.writer.builder.define(member, type_, body.term)
            }
            _ => self.writer.builder.rewrite_body(member, body.term),
        }
    }

    fn write_external(
        &mut self,
        member: Member,
        type_: &Typed,
        mark: Option<Class>,
        variadic: Option<u32>,
        stated: (luminus_terms::Polarities, Option<u8>, bool),
    ) {
        self.writer
            .builder
            .external_held(member, type_.term, mark, variadic, stated);
    }
}

impl TypedForRules for Typed {
    fn standing_for_walk(mut self, unknown: Unknown) -> Self {
        self.holding = Some(Holding::of_walk(unknown));
        self
    }

    fn holding_taken(&mut self) -> Option<Box<Holding>> {
        self.holding.take()
    }
}

/// A part whose type the rules find, which stands wherever a part does.
impl From<Typed<Inferable>> for Typed {
    fn from(part: Typed<Inferable>) -> Self {
        let term = part.term.term();
        part.with_class(term)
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
            luminus_rules_block_in_work::run::Differ {
                found: part.type_,
                expected,
                failed: None,
            },
        )
    }
}

/// What the rule of a part found where a type is asked answers: the part
/// at the type or given back, or that its comparison waits.
type Checking<'s> = Next<CheckedWaits>;

/// Where the rule of a part found where a type is asked stopped at a
/// comparison that is blocked: the part, and the type asked.
pub struct CheckedWaits {
    found: Typed,
    expected: Expected,
}

impl CheckedWaits {
    /// The part, at the type asked: true where the comparison held, so
    /// made under the refinement in force there.
    fn at_type(self, check: &Typing<'_, '_>) -> Typed {
        let Self { found, expected } = self;
        Typed {
            term: found.term,
            type_: expected.type_,
            made: Made {
                refined: check.machine.region().refined(),
                attempt: check.work.attempt_now(),
                ..found.made
            },
            value: found.value,
            holding: found.holding,
        }
    }
}

impl GoesOn for CheckedWaits {
    type Step = Checked;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Result<Checked, Refusal> {
        Ok(Ok(self.at_type(check)))
    }

    /// Two types found apart once the driver answered: the part given
    /// back, as where they are apart at once.
    fn refused<'s>(self, _: &mut Typing<'_, 's>, refusal: Refusal) -> Result<Checked, Refusal> {
        match refusal {
            refusal if refusal.is_mismatch() => {
                Ok(Err(Mismatched(self.found, self.expected.type_)))
            }
            refusal => Err(refusal),
        }
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for CheckedWaits {}

/// A type, in a live attempt: what a part is asked at. Only a rule of
/// this crate makes one (`expected`), in the attempt now. It does not
/// carry the type a rule wanted there: a driver has one made for a goal
/// it picks (`as_type`, `any_type`). What it guards is the attempt. A
/// driver cannot choose it, and a rule that takes one reads its type
/// through `Check::asked_at`, which refuses one made in an attempt given
/// up, whose type was taken back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expected {
    type_: Value,
    attempt: u32,
}

impl Expected {
    /// The type.
    #[must_use]
    pub fn type_(&self) -> Value {
        self.type_
    }
}

impl<'s> Typing<'_, 's> {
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
            Some((term, _)) => Ok(slot(self.writer.form(term)).ok_or(Wrong::malformed())?),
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
        self.stated_value(value, type_, naming)
    }

    /// The node of a term the driver of a finished term reads.
    pub(crate) fn read_node(term: Term, environment: Environment) -> Fresh {
        Fresh::read(term, environment)
    }

    /// The type a rule asks a part at, made here.
    pub(crate) fn expected(&self, type_: Value) -> Expected {
        Expected {
            type_,
            attempt: self.work.attempt_now(),
        }
    }

    /// The type a part is asked at, as a rule takes it from its driver.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was made in an attempt given up.
    pub(crate) fn asked_at(&self, expected: Expected) -> Result<Value, Wrong> {
        self.work.alive(expected.attempt)?;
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
        let writing = &mut *self.writer;
        let environment = writing.environment(node);
        let term = writing.write(node, make);
        let depth = writing.depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.count_kept().position(),
                logged: None,
                check: self.work.identity(),
                frame: false,
                refined: self.converting().refinement(),
                attempt: self.work.attempt_now(),
                binder: self.innermost_binder(),
            },
            value: std::cell::Cell::new(None),
            holding,
        }
    }

    /// A part a rule takes as `take` does, where `takes_frame` says
    /// whether the rule is one that takes the mark of a cell: `end_cell`
    /// at its mark, or a statement that opens a value (`Made::frame`).
    ///
    /// # Errors
    ///
    /// As `take`, and `Misplaced` for a part that holds a mark taken by
    /// a rule that takes none.
    pub(crate) fn take_frame<C: Checkable>(
        &mut self,
        part: &Typed<C>,
        takes_frame: bool,
    ) -> Result<(), Wrong> {
        self.take_place_frame(part, takes_frame)?;
        // What may not end it holds stands where it is taken.
        self.part_holds_taken(part)
    }

    /// A part a rule takes to read a field of it or to call it, which
    /// gives what it holds that may not end to what the rule makes
    /// (`holds.rs`).
    pub(crate) fn take_passing<C: Checkable>(
        &mut self,
        part: &Typed<C>,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        self.take_place(part)?;
        Ok(part.holding.clone())
    }

    pub(crate) fn take_place<C: Checkable>(&mut self, part: &Typed<C>) -> Result<(), Wrong> {
        self.take_place_frame(part, false)
    }

    fn take_place_frame<C: Checkable>(
        &mut self,
        part: &Typed<C>,
        takes_frame: bool,
    ) -> Result<(), Wrong> {
        if part.made.check != self.work.identity() {
            return Err(Wrong::Misplaced);
        }
        self.work.alive(part.made.attempt)?;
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
            Some(logged) => self.count_kept_mut().stands(logged),
            None if part.made.position != self.count_kept().position() => {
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
    // tidy(as_it_stands): whether the value kept of a part is still the suspension of its term: a
    // question of the value as kept, not of its head
    pub fn value<C: Checkable>(&mut self, typed: &Typed<C>) -> Result<Value, Wrong> {
        let now = self.machine.region().dropped();
        let root = self.machine.root();
        if let Some((value, found)) = typed.value.get() {
            // A value is still the one kept where nothing was dropped
            // since, and a suspension where its node is still the closure
            // of the term.
            let kept = found == now
                || value.as_it_stands().suspended().is_some_and(|suspended| {
                    self.machine.region().still(suspended).is_some_and(|node| {
                        let closure = node.closure();
                        closure.term() == typed.term.into()
                            && closure.environment() == typed.made.environment
                            && closure.instance() == root
                    })
                });
            if kept {
                return Ok(value);
            }
        }
        let value =
            self.machine
                .argument(self.writer, root, typed.term.into(), typed.made.environment)?;
        typed.value.set(Some((value, now)));
        Ok(value)
    }

    /// The term of a part a rule writes where the rules find its type, as
    /// `here`, from a part that comes by a step any part answers: a
    /// constructor of the term of a cast or an `ap`, of a primitive. The
    /// part's class is read off its term, and a part that only checks,
    /// which its driver should have bound with its type
    /// (`Check::with_its_type`), is refused as the driver of a finished
    /// term refuses it. O(1) beside the reading of its class.
    ///
    /// # Errors
    ///
    /// `FunctionUnexpected`, `TupleUnexpected` or `SequenceUnexpected`
    /// where the part only checks.
    pub(crate) fn here_inferred(&mut self, part: &Typed) -> Result<Inferable, Wrong> {
        let term = self.inferring_term(part.term)?;
        Ok(self.raised_from(term, part))
    }

    /// A term of a part, of its class, raised from where the part was
    /// made to the binders open now; where that makes an unknown, its row
    /// is the part's (`Check::give_part`). O(1).
    fn raised_from<C: Checkable, D: Checkable>(&mut self, term: C, part: &Typed<D>) -> C {
        let (term, made) = self.writer.raise(term, part.made.depth);
        if let Some(unknown) = made {
            self.working()
                .give_part(unknown, part.type_, part.made.environment);
            self.counting().made_as(
                unknown,
                luminus_rules_block_in_work::entries::MadeAs::Raised,
            );
        }
        term
    }

    /// A part a walk taken up gives, inside `resume`: it stands where the
    /// walk stood, so the events of a part the walk kept from before,
    /// walked apart, are placed here. The answer has none left to place,
    /// and is written as the solution of its unknown (`fill_unknown`).
    /// O(1).
    pub fn taken_up(&mut self, part: Typed) -> Typed {
        self.carried_stands(part)
    }

    /// The part, with the record of a walk it carries placed here: for
    /// a walk taken up (`taken_up`), and for the bracket of a part walked
    /// apart, where what an inner walk gave stands inside the outer one
    /// (`walked_apart`). O(1).
    pub(in crate::kernel) fn carried_stands<C: Checkable>(
        &mut self,
        mut part: Typed<C>,
    ) -> Typed<C> {
        if let Some(logged) = part.made.logged.take() {
            self.count_kept_mut().stands(logged);
        }
        part
    }

    /// The part of a value written back (`Check::written_back`): a term
    /// written at the scope now, whose value is the one it was written
    /// from, which a comparison then meets as it stands elsewhere, and
    /// not one evaluated again from the term. O(1).
    pub(in crate::kernel) fn written_from(
        &mut self,
        term: Term,
        type_: Value,
        value: Value,
    ) -> Typed {
        let environment = self.writer.environment_now();
        let part = self.part_now(term, type_, environment);
        part.value
            .set(Some((value, self.machine.region().dropped())));
        part
    }

    /// Gives up a part that no rule takes: the events of its walk apart
    /// stand nowhere, and its uses are spent on no path (`spent`). What
    /// else the walk did stays: an unknown it made is one of its
    /// statement, solved by a stage or said open where the statement
    /// ends, as any other. A part walked in place has no events to give
    /// up. O(the locals the walk used and their uses).
    pub fn given_up<C: Checkable>(&mut self, part: Typed<C>) {
        if let Some(logged) = part.made.logged {
            self.count_kept_mut().placed_nowhere(logged);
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
        self.work.alive(found.made.attempt)?;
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
    pub fn again<C: Checkable>(&self, typed: &Typed<C>) -> Result<Typed<C>, Wrong> {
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
    pub(crate) fn given_back<C: Checkable>(
        &mut self,
        term: C,
        type_: Value,
        environment: Environment,
    ) -> Typed<C> {
        let mut part = self.part_now(term, type_, environment);
        part.made.logged = Some(Logged::NOTHING);
        part
    }

    /// The serial of the innermost binder of the scope the writer stands
    /// in, open or set aside (`TermBuilder::binder_serial`); 0 at the
    /// outermost. O(1) beside the levels set aside it walks.
    fn innermost_binder(&self) -> u32 {
        self.writer
            .depth()
            .innermost()
            .and_then(|level| self.writer.binder_serial(level))
            .unwrap_or(0)
    }

    /// Whether a part stands in the scope it was made in: its term names
    /// no binder, or the binder that was innermost where it was made is
    /// at its level in the scope now, open or set aside. Binders nest, so
    /// the ones outside it are those of the part's scope too. A part made
    /// under a binder closed since, or at a level past the scope now, is
    /// not. O(1) beside the levels set aside it walks.
    fn in_its_scope<C: Checkable>(&self, part: &Typed<C>) -> bool {
        if self.writer.is_closed(part.term.into()) {
            return true;
        }
        let Some(level) = part.made.depth.innermost() else {
            return true;
        };
        self.writer.binder_serial(level) == Some(part.made.binder)
    }

    /// A part of a term a rule wrote under the binders open now, read in
    /// an environment, which holds nothing that may not end: no mention
    /// of a definition stands in it as a part.
    pub(super) fn part_now<C: Checkable>(
        &mut self,
        term: C,
        type_: Value,
        environment: Environment,
    ) -> Typed<C> {
        let depth = self.writer.depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.count_kept().position(),
                logged: None,
                check: self.work.identity(),
                frame: false,
                refined: self.converting().refinement(),
                attempt: self.work.attempt_now(),
                binder: self.innermost_binder(),
            },
            value: std::cell::Cell::new(None),
            holding: None,
        }
    }
}

impl<'s> Typing<'_, 's> {
    /// A former, of a type a rule typed, with `parameters` parameters
    /// and the bytes of the tag an attribute fixes.
    pub(crate) fn write_former(
        &mut self,
        member: Member,
        type_: &Typed,
        parameters: u32,
        tag: Option<luminus_terms::TagWidth>,
    ) {
        self.writer
            .builder
            .former(member, type_.term, parameters, tag);
    }

    /// A constructor of a former, of a type a rule typed, with its name
    /// where the source names it.
    pub(crate) fn write_constructor(
        &mut self,
        member: Member,
        former: Member,
        type_: &Typed,
        name: Option<&str>,
    ) {
        self.writer
            .builder
            .constructor(member, former, type_.term, name);
    }
}

impl<'s> Typing<'_, 's> {
    /// A value that is a type, as the type a rule asks a part at: a goal.
    ///
    /// # Errors
    ///
    /// `NotAType` where the type of the value is no sort.
    // tidy(as_it_stands): a function type, a tuple type or a row is a type by its form; any other
    // value, an unknown among them, is read by the rule of a type, which waits on it
    pub fn as_type(&mut self, value: Value) -> Result<Expected, Refusal> {
        let forced = self.converting().force(value)?;
        // A function type, a tuple type or a row is a type by its form,
        // and is not written back to be read so.
        if !forced.as_it_stands().type_by_its_form() {
            let type_ = self.type_of_value(forced)?.ok_or(Wrong::NotAType)?;
            self.is_sort(type_)?;
        }
        Ok(self.expected(value))
    }
}
