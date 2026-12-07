//! The scope of a sequence: the names of one frame its statements fill in
//! order (`Names`), the sequence a rule fills (`Sequence`), where its next
//! statement stands, and the statements it writes.
//!
//! A sequence is typed in a loop over one frame, as it is evaluated
//! (`luminus_values`, `sequences.rs`): the two rules of a statement give each name a
//! binding, a local with the type found and the value. Time and space
//! O(1) for each name beside the typing of its value, and no nesting for
//! their number (Lean's `infer_let`, `src/kernel/type_checker.cpp`, walks
//! nested `let`s in a loop the same way). Whoever drives the rule may fill
//! the names of one sequence in several frames, each inside the one
//! before, where it does not know their number ahead.
//!
//! Time: O(1) to open a frame, give a name or write a statement, beside
//! the term written; O(what was added since) to go back to a mark.
//! Space: one slot of the region for each name.

use crate::forms::matching::Taking;
use crate::kernel::entries::OpenEntriesForRules;
use crate::kernel::layer::Typing;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::typed::{Expected, Typed};
use crate::value::{Environment, Frame, Local, Value};
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::log::Raised;
use luminus_rules_use_count::rules_only::EntriesForRules;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::Unknown;
use luminus_terms::{Bound, Name, Term};

/// The names of a sequence, some bound: one frame that its statements
/// fill in order.
#[derive(Clone, Copy, Debug)]
pub struct Names {
    pub(super) outside: Environment,
    pub(super) frame: Frame,
    pub(crate) given: u32,
    pub(crate) slots: u32,
}

impl Names {
    /// The environment of the names bound so far.
    #[must_use]
    pub(super) fn inside(&self) -> Environment {
        Environment::of(self.outside, self.frame, self.given)
    }

    /// How many names it still takes.
    #[must_use]
    fn left(&self) -> usize {
        (self.slots - self.given) as usize
    }
}

/// A sequence a rule fills: the names of one frame, the type expected of
/// it where one is known, and of what follows where a statement changed
/// that, whether it owes that type to be a proposition, the statements
/// written, and the statements that took a value apart, which end with
/// it. Only the rules make one and add to it.
#[derive(Debug)]
pub struct Sequence {
    /// The environment it stands in.
    pub(crate) outside: Environment,
    pub(crate) names: Names,
    /// The type expected of the sequence whole.
    pub(crate) expected: Option<Expected>,
    /// The type expected of what follows, where a statement that took a
    /// value apart by a motive that reads it changed it: the motive at
    /// the constructor it took (`continues_at`). None while it is the
    /// type expected of the sequence.
    from_here: Option<Expected>,
    pub(crate) owes: bool,
    /// Whether its rules write its statements: its node is to write.
    pub(crate) writes: bool,
    /// The binders open in the writer where it was opened.
    depth: luminus_terms::Depth,
    pub(crate) written: Statements,
    /// What its statements left open to its end, in the order they
    /// opened it: what a statement that took a value apart learned, and
    /// the rest of the sequence a label made its body.
    pub(crate) opened: Vec<Opened>,
    /// What it gives where it ends (`SequenceHeld`); none where it holds no call
    /// that is no term, leans on no member not decided yet and has no
    /// statement reserved, as most sequences. One that holds some is
    /// counted by the check until it ends (`CountKept::sequences_holding`).
    pub(crate) held: Option<Box<SequenceHeld>>,
    /// How many calls were typed and members leaned on, not bound, where
    /// it was opened: a driver's mark moves into it only those since
    /// (`held_by_sequence`). The attempt it was opened in is the one its
    /// `InAttempt` holds.
    opened_at: (u32, u32),
}

/// What a sequence gives where it ends: what the calls bound in front of
/// its statements hold, which the rules join where they bind each
/// (`bind_in_front`, `held_by_sequence`), and each statement reserved in
/// it (`Check::reserve`), whose part gives its verdict once walked
/// (`Check::settle_reserved`). The sequence reads that verdict where it
/// ends, or leans on the statement where its part is not walked yet, so
/// what a walk taken up typed is held by the rules alone, whoever drops
/// what the walk answered.
#[derive(Debug, Default)]
pub(crate) struct SequenceHeld {
    pub(crate) holds: luminus_rules_use_count::log::Holds,
    pub(crate) reserved: Vec<Unknown>,
}

/// Where a sequence stood (`Sequence::mark`): only the sequence makes
/// one and goes back to it, once.
#[derive(Debug)]
#[must_use]
pub struct SequenceMark {
    names: Names,
    expected: Option<Expected>,
    from_here: Option<Expected>,
    owes: bool,
    statements: usize,
    bound: u32,
    opened: usize,
    /// What it held and how many statements it had reserved; none where
    /// it held nothing, and the check's count of sequences that hold is
    /// taken back by the check's own checkpoint.
    held: Option<(luminus_rules_use_count::log::HoldsMark, usize)>,
}

/// What a statement of a sequence leaves open to the end of the sequence.
#[derive(Debug)]
pub(crate) enum Opened {
    Taking(Taking),
    Label(crate::forms::join::LabelFrame),
    /// A variable a statement opened, defined as the constructor of its
    /// names to the end of the sequence: the refinement before it.
    Refined(Option<crate::value::Refinement>),
}

impl InAttempt<Sequence> {
    /// Says that the sequence holds what a walk taken up typed in a
    /// statement reserved in it (`Check::settle_reserved`): what it holds
    /// already where it ends (`SequenceHeld`). A sequence of an attempt given up
    /// holds nothing more: every rule that reads it refuses it.
    pub fn holds_walk(
        &mut self,
        check: &mut Typing<'_, '_>,
        held: &luminus_rules_use_count::log::WalkHeld,
    ) {
        if let Ok(sequence) = self.open(&*check.work) {
            sequence.hold(check, held.verdict(), held.members());
        }
    }

    /// Says that the sequence leans on what may be a call that is no
    /// term, not decided yet: it holds more than it may, which only
    /// refuses more. A sequence of an attempt given up holds nothing
    /// more: every rule that reads it refuses it.
    pub fn leans_on(
        &mut self,
        check: &mut Typing<'_, '_>,
        leaned: luminus_rules_block_in_work::entries::Leaned,
    ) {
        if let Ok(sequence) = self.open(&*check.work) {
            sequence.hold(
                check,
                luminus_rules_block_in_work::entries::Verdict::Undecided,
                &[leaned],
            );
        }
    }
}

impl Sequence {
    /// Joins what one more part bound in front holds; one that is not a
    /// term is counted by the check until the sequence ends, so a
    /// sequence dropped with calls in it leaves its statement unable to
    /// end. O(the members).
    pub fn hold(
        &mut self,
        check: &mut Typing<'_, '_>,
        verdict: luminus_rules_block_in_work::entries::Verdict,
        members: &[luminus_rules_block_in_work::entries::Leaned],
    ) {
        if verdict == luminus_rules_block_in_work::entries::Verdict::Term {
            return;
        }
        self.held(check).holds.join(verdict, members);
    }

    /// Keeps a statement reserved in the sequence (`Check::reserve`),
    /// whose verdict it reads where it ends (`SequenceHeld`). O(1).
    pub fn reserves(&mut self, check: &mut Typing<'_, '_>, reserved: Unknown) {
        self.held(check).reserved.push(reserved);
    }

    /// What the sequence gives where it ends, made where it first holds
    /// something, and counted by the check from then on. O(1).
    fn held(&mut self, check: &mut Typing<'_, '_>) -> &mut SequenceHeld {
        if self.held.is_none() {
            check.count_kept_mut().sequence_holds(true);
        }
        self.held.get_or_insert_with(Box::default)
    }

    /// Where the sequence stands, for an attempt of its driver that may
    /// be given up (`back`). O(1).
    pub fn mark(&self) -> SequenceMark {
        SequenceMark {
            names: self.names,
            expected: self.expected,
            from_here: self.from_here,
            owes: self.owes,
            statements: self.written.statements.len(),
            bound: self.written.bound,
            opened: self.opened.len(),
            held: self
                .held
                .as_ref()
                .map(|held| (held.holds.mark(), held.reserved.len())),
        }
    }

    /// Takes the sequence back to a mark of its own: the statements
    /// written since, the names they bound, what they opened and what
    /// they hold are gone, as the check they were written in is taken
    /// back by its checkpoint. O(what was added since).
    pub(super) fn back(&mut self, mark: SequenceMark) {
        let SequenceMark {
            names,
            expected,
            from_here,
            owes,
            statements,
            bound,
            opened,
            held,
        } = mark;
        self.names = names;
        self.expected = expected;
        self.from_here = from_here;
        self.owes = owes;
        self.written.statements.truncate(statements);
        self.written.bound = bound;
        self.opened.truncate(opened);
        match (held, &mut self.held) {
            (Some((holds, reserved)), Some(now)) => {
                now.holds.back(holds);
                now.reserved.truncate(reserved);
            }
            (None, now) => *now = None,
            (Some(_), None) => unreachable!("a sequence drops what it holds only where it ends"),
        }
    }

    /// The environment of the names bound so far.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.names.inside()
    }

    /// The type expected of what follows, where one is known: of the
    /// sequence, or what a statement that took a value apart changed it
    /// to.
    #[must_use]
    pub fn expected(&self) -> Option<Expected> {
        self.from_here.or(self.expected)
    }

    /// What follows has the type a statement that took a value apart
    /// gives it, the motive at the constructor it took.
    pub(crate) fn continues_at(&mut self, expected: Expected) {
        self.from_here = Some(expected);
    }

    /// Whether its rules write its statements.
    #[must_use]
    pub fn writes(&self) -> bool {
        self.writes
    }

    pub fn names_mut(&mut self) -> &mut Names {
        &mut self.names
    }

    pub(super) fn set_expected(&mut self, expected: Expected) {
        self.expected = Some(expected);
    }

    /// Where its next statement stands: the binders open before it are
    /// those open where the sequence was opened and its names so far.
    pub fn next_at(&self) -> StatementAt {
        StatementAt(self.depth.deeper(self.written.bound))
    }

    /// A statement a rule wrote, in the order of the sequence. The one
    /// place a statement is written: its terms are taken where it stands
    /// (`Check::statement_part`).
    // tidy(decides statements_push): the one writer of a statement of a sequence a rule writes
    pub fn push_written(&mut self, statement: luminus_terms::Bound) {
        if self.writes {
            self.written.statements.push(statement);
        }
    }
}

/// Where a statement of a sequence a rule writes stands: how many
/// binders are open in the writer before it, which the sequence derives
/// (`Sequence::next_at`) and no rule reads off where the writer stands.
#[derive(Clone, Copy, Debug)]
pub struct StatementAt(luminus_terms::Depth);

impl<'s> Typing<'_, 's> {
    /// Opens the frame of a sequence that binds `slots` names, inside an
    /// environment. O(1) in time, and one slot of the region for each
    /// name.
    pub(super) fn names(&mut self, environment: Environment, slots: usize) -> Names {
        let frame = self.machine.values().frame(environment, slots);
        Names {
            outside: environment,
            frame,
            given: 0,
            slots: slots as u32,
        }
    }

    /// Gives the next name of a sequence a binding of a type and a value.
    pub(crate) fn give_name(
        &mut self,
        sequence: &mut Names,
        type_: Value,
        value: Value,
    ) -> Result<Local, Wrong> {
        let binding = self.machine.values().binding(type_, value);
        self.give_value(sequence, binding)?;
        Ok(binding)
    }

    /// Gives the next name of a sequence what it stands for.
    /// Makes room for `names` more names in a sequence that is being
    /// written: where it takes fewer, a frame at least twice as large
    /// goes on inside it, so n names cost O(n) slots. A sequence read
    /// from a finished term states its names and is never given room.
    /// A sequence opened in an attempt given up is given none: every rule
    /// that reads it refuses it.
    pub fn room(&mut self, sequence: &mut InAttempt<Sequence>, names: usize) {
        if let Ok(sequence) = sequence.open(&*self.work) {
            self.room_in(&mut sequence.names, names);
        }
    }

    pub(crate) fn room_in(&mut self, sequence: &mut Names, names: usize) {
        if sequence.left() < names {
            let slots = (2 * sequence.slots as usize).max(names);
            *sequence = self.names(sequence.inside(), slots);
        }
    }

    /// Opens a sequence that binds `slots` names or more, of the type
    /// expected of it where one is: a rule of a statement reads that type
    /// here, and what the sequence owes is asked when it ends
    /// (`sequence_ends`). O(1) in time, and one slot of the region for
    /// each name.
    pub fn sequence(
        &mut self,
        node: Fresh,
        expected: Option<Expected>,
        slots: usize,
    ) -> InAttempt<Sequence> {
        let environment = self.writer.environment(node);
        let sequence = Sequence {
            outside: environment,
            names: self.names(environment, slots),
            expected,
            from_here: None,
            owes: false,
            writes: Typing::<'_, 's>::existing(node).is_none(),
            written: Statements::default(),
            opened: Vec::new(),
            depth: self.writer.depth(),
            held: None,
            opened_at: {
                let raised = self.counting().raised();
                raised.counts()
            },
        };
        InAttempt::made(&*self.work, sequence)
    }

    /// As `statement_written`, `under` more binders of the statement's
    /// own: the motive a statement states, under its binder.
    pub(crate) fn statement_written_under(
        &mut self,
        at: StatementAt,
        under: u32,
        term: luminus_terms::Term,
        type_: Value,
    ) -> Result<luminus_terms::Term, Wrong> {
        let writing = &mut *self.writer;
        let made = (writing.depth(), writing.environment_now());
        self.statement_term(at, under, term, made, type_)
    }

    /// The term of a statement, written under the binders and in the
    /// environment `made` says, as it stands where the sequence says the
    /// statement stands.
    fn statement_term<C: luminus_terms::Checkable>(
        &mut self,
        at: StatementAt,
        under: u32,
        written: C,
        made: (luminus_terms::Depth, Environment),
        type_: Value,
    ) -> Result<C, Wrong> {
        let (depth, environment) = made;
        let Some((term, unknown)) = self.writer.raise_to(written, depth, at.0.deeper(under)) else {
            return Err(Wrong::Misplaced);
        };
        if let Some(unknown) = unknown {
            self.working().give_part(unknown, type_, environment);
            self.counting().made_as(
                unknown,
                luminus_rules_block_in_work::entries::MadeAs::Raised,
            );
        }
        Ok(term)
    }

    /// Opens, in the writer, the binder of a local, which keeps the level
    /// of the binder (`Check::level_in`). O(1).
    pub(crate) fn bind_local(
        &mut self,
        node: Fresh,
        local: Option<Local>,
    ) -> Option<luminus_terms::Variable> {
        let variable = self.writer.bind(node)?;
        if let Some(local) = local {
            let level = variable.level();
            self.machine.values().set_level(local, level);
        }
        Some(variable)
    }

    /// The value of a term of the block in work under one more value
    /// than an environment holds: a motive at a value.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub(crate) fn under(
        &mut self,
        term: Term,
        environment: Environment,
        value: Value,
    ) -> Result<Value, Wrong> {
        let frame = self.machine.values().frame(environment, 1);
        self.machine.values().give_in_frame(frame, 0, value);
        self.working()
            .evaluate(term, Environment::of(environment, frame, 1))
    }
}

/// The statements of a sequence being written, each with the binders of
/// the names it binds, and how many names those are: a sequence with no
/// end yet, which `SequenceEnds::ended` writes with its result, in one
/// call of the builder. Only the rules of a statement add to it.
#[derive(Default, Debug)]
pub(crate) struct Statements {
    pub(crate) statements: Vec<Bound>,
    bound: u32,
}

impl<'s> Typing<'_, 's> {
    /// Says that what was typed since `mark` stands in the sequence and no
    /// longer in the statement in work: the entry of a label, whose calls
    /// give the value of the sequence from there, the mark made where the
    /// label began (`LabelEntry::ends`). The sequence holds it
    /// (`sequence_ends`). O(the members leaned on since).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the mark was made in an attempt given up, or
    /// before the sequence was opened: the calls it would move were not
    /// typed in the sequence.
    pub(crate) fn held_by_sequence(
        &mut self,
        sequence: &mut Sequence,
        mark: Raised,
    ) -> Result<(), Wrong> {
        self.work.alive(mark.attempt())?;
        let (new, undecided) = sequence.opened_at;
        let (marked_new, marked_undecided) = mark.counts();
        if marked_new < new || marked_undecided < undecided {
            return Err(Wrong::Misplaced);
        }
        let verdict = self.count_kept().verdict_since(mark);
        let members = self.count_kept().undecided_since(mark).to_vec();
        sequence.hold(self, verdict, &members);
        self.count_kept_mut().bound_since(mark);
        Ok(())
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait ScopeForRules<'s> {
    fn give_value(&mut self, sequence: &mut Names, value: impl Into<Value>) -> Result<(), Wrong>;

    /// The term of a part of a statement, as it stands where the statement
    /// does, `under` more binders of the statement's own names: taken from
    /// where the sequence says the statement stands, so that no binder the
    /// writer opened since, its own name's included, raises it too far.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was made under more binders than that.
    fn statement_part<C: luminus_terms::Checkable>(
        &mut self,
        at: StatementAt,
        under: u32,
        typed: &Typed<C>,
    ) -> Result<C, Wrong>;

    /// A term written where the writer stands, as it stands where a
    /// statement does: the type a statement states, written back.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the writer stands under more binders than that.
    fn statement_written(
        &mut self,
        at: StatementAt,
        term: luminus_terms::Term,
        type_: Value,
    ) -> Result<luminus_terms::Term, Wrong>;

    /// Opens, in the writer, the binder of the next name of a sequence a
    /// rule writes, and stands the writer inside it: the name, which the
    /// statement that binds it carries (`luminus_terms`, `Bound`).
    fn named_in(
        &mut self,
        sequence: &mut Sequence,
        name: Option<Name>,
    ) -> (luminus_terms::Variable, Option<Name>);
}

impl<'s> ScopeForRules<'s> for Typing<'_, 's> {
    fn give_value(&mut self, sequence: &mut Names, value: impl Into<Value>) -> Result<(), Wrong> {
        if sequence.given == sequence.slots {
            return Err(Wrong::malformed());
        }
        self.machine
            .values()
            .give_in_frame(sequence.frame, sequence.given, value);
        sequence.given += 1;
        Ok(())
    }

    fn statement_part<C: luminus_terms::Checkable>(
        &mut self,
        at: StatementAt,
        under: u32,
        typed: &Typed<C>,
    ) -> Result<C, Wrong> {
        let made = (typed.depth(), typed.environment());
        self.statement_term(at, under, typed.term(), made, typed.type_())
    }

    fn statement_written(
        &mut self,
        at: StatementAt,
        term: luminus_terms::Term,
        type_: Value,
    ) -> Result<luminus_terms::Term, Wrong> {
        self.statement_written_under(at, 0, term, type_)
    }

    // tidy(as_it_stands): the value at the level of a name of the sequence, which its statement
    // gave: the local whose level the writer sets where it is one
    fn named_in(
        &mut self,
        sequence: &mut Sequence,
        name: Option<Name>,
    ) -> (luminus_terms::Variable, Option<Name>) {
        // The name the writer binds is the value at its level inside the
        // sequence, given already.
        let level = self.writer.depth().next_binder();
        let named = self.machine.region().at_level(sequence.inside(), level);
        let variable = self.writer.bind_new();
        if let Some(local) = named.and_then(|named| named.as_it_stands().local()) {
            self.machine.values().set_level(local, variable.level());
        }
        sequence.written.bound += 1;
        self.writer.stand_in(Fresh::NEW, sequence.inside());
        (variable, name)
    }
}
