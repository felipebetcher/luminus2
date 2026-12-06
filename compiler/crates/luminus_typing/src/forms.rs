//! Typing: the rules, and the type of a finished term.
//!
//! A rule is a method that owns the order of its steps and its checks, and
//! takes each part it types from whoever drives it: the type of an
//! argument, of a binder, of a branch. So a rule is written once and has
//! two drivers. The rules', `infer` and `check` below, walks a finished
//! term. A checker's walks the source, and writes the term as each
//! part is typed. A rule with parts is a value its driver advances, a
//! step at a time (`call.rs`, whose top says the pattern). Here are
//! `is_sort`, `projection` and `mention`, which answer at once, and the
//! rules of a sequence: `sequence`, `read_type`, `bind_type` with
//! `Binding::answer` and `Valued::bound`, `open_statement` and
//! `sequence_ends`. Elsewhere are `call` and `tuple` (`call.rs`),
//! `function_type`, `tuple_type`, `function` and `function_of`
//! (`binders.rs`), `eliminate` and `take_statement` (`matching.rs`), the
//! rules whose every premise is a part (`parts.rs`), the join point and
//! the label (`join.rs`), and the rules of a declaration (`admit.rs`).
//! Whether a call is a term, and what a definition runs, are the rules
//! of `action.rs`, which `call`, `mention_type` and `function` ask.
//!
//! A sort holds the level it stands at (`level.rs`): the type of a sort
//! is a sort one level up, a function type and a tuple type stand at the
//! `max` of the levels of their parts, and a type found fits the type
//! expected at levels as low or lower (`fits`, `has_type_or_waits`).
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
//! A record is a tuple type, or a `type` of one constructor applied to
//! its parameters: `record` gives the telescope of its fields.
//! `open_statement` walks that telescope once for all the fields, O(the
//! fields); `projection` walks it up to its field, O(the fields before
//! it), as Lean's `infer_proj` does.
//!
//! A telescope is the binders of a function type taken one at a time: the
//! type of the next binder, under the values given for those before it,
//! then the result. Every rule that meets a function type goes through it.
//!
//! A function is checked against a function type and never inferred, since
//! the type of its body is a value and no term: a function stands where a
//! function type is expected, which is where the language lets one be
//! written. A tuple is checked against a tuple type the same way, since a
//! later field's type may mention an earlier field. Where either must have
//! its type found, a statement of a sequence binds it with its type.
//!
//! The rule of a call asks its driver for every argument and searches for
//! none (`call.rs`). A default is a part of the function type: the rules of a function type and of a tuple type ask their
//! driver for it and check it against its binder. A type
//! that has one value is built by `one_value`, for a binder or a hole of
//! such a type.
//!
//! A rule also says where each part it asks for stands, for the count of
//! uses (`log.rs`): erased, given to a binder of a type and a mark, the
//! result of a function. It says so before it asks its driver for the
//! part, and a driver says only where the part is in the source
//! (`Check::at`) and, for a part it walks before the rule that takes it,
//! that it is a subject (`Check::subject`). So a driver holds nothing of
//! the classes or of the count. The kind of a function type that states
//! none, and whether a type belongs to a marked sort, are found by the
//! rules of `class.rs`.
//!
//! Time: for the driver of a finished term, one visit for each term and environment
//! in an erased position, through the memo of types, a closed term
//! counting once whatever its environment (Rocq keys its typing cache the
//! same way, `kernel/hConstr.ml`), and one visit for each place a term
//! stands in a counted position, since its uses are counted there; plus
//! the conversions the rules ask. Space: one entry for each visit. A rule
//! itself is O(1) for each part it is given, beside the class of the type
//! of a binder.
//!
//! tidy(scope names_every_part): the driver of a finished term
//!
//! tidy(tests_variant Form): the driver of a finished term, which reads a form by a pattern that
//! names every part (`the_driver_names_every_part_of_a_form`)

pub mod binders;
pub mod call;
pub mod decided;
pub mod declarations;
pub mod equality;
pub mod join;
pub mod keys;
pub mod main_type;
pub mod matching;
pub mod numbers;
pub mod proposition;
pub mod verdict;

use luminus_conversion::for_rules::ConvertingForRules;
use luminus_conversion::weak_head::SettledHead;
use luminus_count::for_rules::{CountingForRules, SubjectForRules};
use luminus_terms::ConstructorNumber;
use luminus_terms::Unknown;
use luminus_terms::{
    Binder, Bound, Class, Declaration, Default, Form, Inferable, Kind, Known, Name, Primitive,
    Read, SequenceStatement, Site, StatementCursor, Target, Term,
};
use luminus_work::for_rules::WorkForRules;

use crate::cells::views::{ViewPart, ViewedPart};
use crate::cells::{Alone, CutPart, CutThroughPart, MendPart, MendThroughPart, SizedPart, Through};
use crate::evaluate::Arm;
use crate::forms::binders::{BindersStep, Closing, FunctionStep};
use crate::forms::call::CallStep;
use crate::forms::equality::ApPart;
use crate::forms::equality::CastPart;
use crate::forms::matching::{
    BranchPart, Hypothesis, MatchEnds, Motive, Offer, RestStep, SplitKind, SplitStep, Taking,
};
use crate::kernel::asked::Asked;
use crate::kernel::layer::Typing;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::parts::{PartStep, Parts};
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::Fitted;
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Next;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::termination::holds::Holding;
use crate::kernel::termination::{AwaitedBody, AwaitedSignature};
use crate::kernel::typed::{Expected, Typed};
use crate::value::{Environment, Frame, Local, Value};
use luminus_conversion::class::Held;
use luminus_conversion::level::Found;
use luminus_conversion::numbers::Numeric;
use luminus_conversion::telescope::Record;
use luminus_conversion::telescope::Telescope;
use luminus_conversion::undecided::Conversion;
use luminus_count::log::{Given, Obligation, Raised, Subject, SubjectKind};
use luminus_count::records::Told;
use luminus_work::builder::Fresh;
use luminus_work::entries::Verdict;
use luminus_work::layer::Nesting;
use luminus_work::run::Rule;
use luminus_work::run::{Refusal, Wrong};

/// How the term of the type of a literal is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Written {
    Mention,
    Applied,
    Other,
}

/// The names of a sequence, some bound: one frame that its statements
/// fill in order.
#[derive(Clone, Copy, Debug)]
pub struct Names {
    pub(crate) outside: Environment,
    pub(crate) frame: Frame,
    pub(crate) given: u32,
    pub(crate) slots: u32,
}

impl Names {
    /// The environment of the names bound so far.
    #[must_use]
    pub fn inside(&self) -> Environment {
        Environment::of(self.outside, self.frame, self.given)
    }

    /// How many names it still takes.
    #[must_use]
    pub fn left(&self) -> usize {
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
    outside: Environment,
    pub(crate) names: Names,
    /// The type expected of the sequence whole.
    expected: Option<Expected>,
    /// The type expected of what follows, where a statement that took a
    /// value apart by a motive that reads it changed it: the motive at
    /// the constructor it took (`continues_at`). None while it is the
    /// type expected of the sequence.
    from_here: Option<Expected>,
    owes: bool,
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
    /// counted by the check until it ends (`Count::sequences_holding`).
    held: Option<Box<SequenceHeld>>,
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
struct SequenceHeld {
    holds: luminus_count::log::Holds,
    reserved: Vec<Unknown>,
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
    held: Option<(luminus_count::log::HoldsMark, usize)>,
}

/// What a statement of a sequence leaves open to the end of the sequence.
#[derive(Debug)]
pub enum Opened {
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
    pub fn holds_walk(&mut self, check: &mut Typing<'_>, held: &luminus_count::log::WalkHeld) {
        if let Ok(sequence) = self.open(check) {
            sequence.hold(check, held.verdict(), held.members());
        }
    }

    /// Says that the sequence leans on what may be a call that is no
    /// term, not decided yet: it holds more than it may, which only
    /// refuses more. A sequence of an attempt given up holds nothing
    /// more: every rule that reads it refuses it.
    pub fn leans_on(&mut self, check: &mut Typing<'_>, leaned: luminus_work::entries::Leaned) {
        if let Ok(sequence) = self.open(check) {
            sequence.hold(check, luminus_work::entries::Verdict::Undecided, &[leaned]);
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
        check: &mut Typing<'_>,
        verdict: luminus_work::entries::Verdict,
        members: &[luminus_work::entries::Leaned],
    ) {
        if verdict == luminus_work::entries::Verdict::Term {
            return;
        }
        self.held(check).holds.join(verdict, members);
    }

    /// Keeps a statement reserved in the sequence (`Check::reserve`),
    /// whose verdict it reads where it ends (`SequenceHeld`). O(1).
    pub fn reserves(&mut self, check: &mut Typing<'_>, reserved: Unknown) {
        self.held(check).reserved.push(reserved);
    }

    /// What the sequence gives where it ends, made where it first holds
    /// something, and counted by the check from then on. O(1).
    fn held(&mut self, check: &mut Typing<'_>) -> &mut SequenceHeld {
        if self.held.is_none() {
            check.sequence_holds(true);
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
    pub(crate) fn back(&mut self, mark: SequenceMark) {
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

    pub fn set_expected(&mut self, expected: Expected) {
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

/// A statement that binds one name, between its type and its value
/// (`DeclaringBinding::answer`, `Binding::answer`).
#[derive(Debug)]
#[must_use]
pub struct Binding {
    mark: Option<Class>,
    /// Whether the statement binds a constant: its value is one the
    /// checker computes.
    constant: bool,
    /// Where the position of the value was entered.
    entry: luminus_count::log::Entry,
    declared: Option<Expected>,
    /// The type the statement writes, typed.
    written: Option<Typed>,
    raised: Raised,
    /// Where the statement writes no type: the value as a subject, and
    /// whether its position is counted.
    untyped: Option<(Subject, bool)>,
}

impl Binding {
    /// The type the statement declares, which its value is checked
    /// against.
    #[must_use]
    pub fn declared(&self) -> Option<Value> {
        self.declared.map(|declared| declared.type_())
    }

    /// The type the statement declares, as the type its value is asked
    /// at.
    #[must_use]
    pub fn expected(&self) -> Option<Expected> {
        self.declared
    }
}

impl InAttempt<Binding> {
    /// The value, walked in the position of the name: compared with the
    /// type the statement declares, before anything of it is taken.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and the unknown the comparison waits on.
    pub fn answer<'s>(self, check: &mut Typing<'s>, value: Typed) -> Rule<Next<Valued>> {
        let valued = Valued {
            binding: self.taken(check)?,
            value,
        };
        let Some(declared) = valued.binding.declared else {
            return Ok(Next::Step(InAttempt::made(check, valued)));
        };
        let declared = check.asked_at(declared)?;
        if valued.value.type_() == declared {
            return Ok(Next::Step(InAttempt::made(check, valued)));
        }
        let compared = check.has_type_or_waits(valued.value.type_(), declared, |check| {
            check.value(&valued.value).map_err(Refusal::from)
        });
        match compared {
            Ok(Compared::Holds) => Ok(Next::Step(InAttempt::made(check, valued))),
            Ok(Compared::Waits(blocked, comparison)) => Ok(Next::Waits(Box::new(Waiting::new(
                valued, blocked, comparison,
            )))),
            Err(refusal) => Err(valued.refusing(check, refusal)),
        }
    }
}

impl Binding {
    /// The position of the name, left.
    fn left<'s>(&self, check: &mut Typing<'s>, type_: Value) {
        match &self.untyped {
            None => check.leave(),
            Some((subject, counted)) => {
                check.leave_untyped(*counted);
                let mark = self.mark;
                check.take_subject(subject, SubjectKind::Held { type_, mark });
            }
        }
    }
}

/// The first step of a statement that binds one name: the position of
/// its type is entered, and the driver walks the type it writes there.
#[must_use]
pub struct DeclaringBinding {
    inside: Environment,
    mark: Option<Class>,
    constant: bool,
    of: std::marker::PhantomData<Unknown>,
}

impl DeclaringBinding {
    /// The environment the type is walked in.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.inside
    }
}

impl InAttempt<DeclaringBinding> {
    /// The type the statement writes, walked in the position entered,
    /// or none: the position of the value is entered, at that type.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, and what the class of the type refuses
    /// of the mark.
    pub fn answer<'s>(
        self,
        check: &mut Typing<'s>,
        written: Option<Typed>,
    ) -> Rule<InAttempt<Binding>> {
        let DeclaringBinding { mark, constant, .. } = self.taken(check)?;
        let taken = match &written {
            Some(written) => check.take(written),
            None => Ok(()),
        };
        check.leave();
        taken?;
        let declared = match &written {
            Some(written) => {
                check.is_sort(written.type_())?;
                Some(check.value(written)?)
            }
            None => None,
        };
        let raised = check.raised();
        let entry = check.entry();
        let untyped = match (constant, declared) {
            (true, type_) => {
                let type_ = type_.unwrap_or(Value::sort(None));
                let entry = check.enter_constant(type_, luminus_count::log::Computes::Always);
                let binding = Binding {
                    mark,
                    constant,
                    entry,
                    declared: declared.map(|declared| check.expected(declared)),
                    written,
                    raised,
                    untyped: None,
                };
                return Ok(InAttempt::made(check, binding));
            }
            (false, Some(type_)) => {
                check.enter_held(type_, mark, Given::name())?;
                None
            }
            (false, None) => {
                // The value stands where its type says, once it is found.
                let subject = check.subject();
                Some((subject, check.enter_untyped()))
            }
        };
        let binding = Binding {
            mark,
            constant,
            entry,
            declared: declared.map(|declared| check.expected(declared)),
            written,
            raised,
            untyped,
        };
        Ok(InAttempt::made(check, binding))
    }
}

/// A statement that binds one name, its value compared with its type and
/// not taken yet: what is left is to bind the name in the sequence.
#[must_use]
pub struct Valued {
    binding: Binding,
    value: Typed,
}

impl InAttempt<Valued> {
    /// The value, taken in the position of the name, and the name bound
    /// from the next statement on, named `name`: the answer is the
    /// binding. The name's binder is open in the writer, and the writer
    /// stands inside it.
    ///
    /// # Errors
    ///
    /// `Misplaced`, and what the class of the type refuses of the mark.
    pub fn bound<'s>(
        self,
        check: &mut Typing<'s>,
        sequence: &mut InAttempt<Sequence>,
        name: Option<Name>,
    ) -> Rule<Local> {
        let Valued { binding, mut value } = self.taken(check)?;
        let sequence = sequence.open(check)?;
        let type_ = binding
            .declared
            .map_or(value.type_(), |declared| declared.type_());
        let holding = check.holds_bound(&mut value);
        let taken = holding.and_then(|holding| {
            check.take(&value)?;
            Ok((holding, check.value(&value)?))
        });
        let mark = binding.mark;
        if binding.constant
            && let Ok((_, computed)) = taken
        {
            check.constant_ends(binding.entry, computed, type_);
        }
        binding.left(check, type_);
        let (holding, bound) = taken?;
        if let Some(mark) = mark {
            check.oblige(Obligation::Fits { mark, type_ })?;
        }
        // The calls of the value stay those of the block around: what
        // holds a new value gives one.
        let verdict = check.verdict_since(binding.raised);
        let members = check.undecided_since(binding.raised).to_vec();
        let named = check.name_value(
            &mut sequence.names,
            (mark, binding.constant, binding.entry),
            type_,
            bound,
            verdict,
            &members,
        )?;
        check.local_holds(named, holding);
        if sequence.writes {
            let at = sequence.next_at();
            let stated = match &binding.written {
                Some(written) => check.statement_part(at, 0, written)?,
                None => {
                    let written = check.write_back(type_, Value::sort(None), &[])?;
                    check.statement_written(at, written, Value::sort(None))?
                }
            };
            let value = check.statement_part(at, 0, &value)?;
            let name = check.named_in(sequence, name);
            sequence.push_written(luminus_terms::Bound::Bind {
                name,
                type_: stated,
                mark,
                constant: binding.constant,
                value,
            });
        }
        Ok(named)
    }
}

impl Valued {
    /// A refused comparison: the position of the name is left, and the
    /// refusal is the answer.
    fn refusing<'s>(self, check: &mut Typing<'s>, refusal: Refusal) -> Refusal {
        let type_ = self
            .binding
            .declared
            .map_or(self.value.type_(), |declared| declared.type_());
        self.binding.left(check, type_);
        refusal
    }
}

impl GoesOn for Valued {
    type Step = InAttempt<Self>;

    fn go_on<'s>(self, check: &mut Typing<'s>) -> Rule<InAttempt<Self>> {
        Ok(InAttempt::made(check, self))
    }

    fn refused<'s>(self, check: &mut Typing<'s>, refusal: Refusal) -> Rule<InAttempt<Self>> {
        Err(self.refusing(check, refusal))
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for Valued {}

/// The first step of the rule of a type read for its value alone
/// (`Check::read_type`): its position is entered.
#[must_use]
pub struct ReadingType {
    entered: (),
}

impl InAttempt<ReadingType> {
    /// The type, walked in the position entered: its value.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, and the unknown its type waits on.
    pub fn answer<'s>(self, check: &mut Typing<'s>, typed: Typed) -> Rule<Value> {
        let ReadingType { entered: () } = self.taken(check)?;
        let taken = check.take(&typed);
        check.leave();
        taken?;
        check.is_sort(typed.type_())?;
        Ok(check.value(&typed)?)
    }
}

/// The end of a sequence whose result is compared with the type
/// expected of it (`Check::sequence_ends`): what the statements opened is
/// in force until the comparison is answered.
pub struct SequenceEnds {
    node: Fresh,
    sequence: Sequence,
    result: Typed,
}

impl<'s> SequenceEnds {
    /// The result, at the type of the sequence: taken, and then what the
    /// statements opened ends, and the node is written.
    fn ended(self, check: &mut Typing<'s>) -> Rule<Typed> {
        let Self {
            node,
            mut sequence,
            mut result,
        } = self;
        // What the result holds that may not end is the sequence's, and so
        // is what the other branches of a statement that takes a value
        // apart hold (`take_ends`).
        let mut held: Vec<Holding> = result
            .holding_taken()
            .map(|held| *held)
            .into_iter()
            .collect();
        let type_ = sequence
            .expected
            .map_or(result.type_(), |expected| expected.type_());
        let taken = check.take(&result);
        let closed = Self::closed(check, node, &mut sequence, &mut held);
        let holding = Holding::joined(held);
        taken?;
        closed?;
        if sequence.owes {
            check.gives_a_proof(type_)?;
        }
        let result = check.here(&result);
        let statements = sequence.written.statements;
        let typed = check.typed(node, type_, holding, |builder| {
            match statements.is_empty() {
                true => result,
                false => builder.sequence(&statements, result),
            }
        });
        Ok(typed)
    }

    /// What the statements that took a value apart learned ends, with
    /// what their other branches hold added to `held`, and the bodies of
    /// the labels close, whatever the answer of the result; the writer
    /// stands where the sequence does.
    fn closed(
        check: &mut Typing<'s>,
        node: Fresh,
        sequence: &mut Sequence,
        held: &mut Vec<Holding>,
    ) -> Result<(), Wrong> {
        let mut closed = Ok(());
        for opened in sequence.opened.drain(..).rev() {
            match opened {
                Opened::Taking(taking) => held.extend(check.take_ends(taking).map(|held| *held)),
                Opened::Refined(before) => check.refine_to(before),
                Opened::Label(frame) => {
                    let ended = check.label_frame_ends(frame);
                    closed = closed.and(ended);
                }
            }
        }
        check.work_mut().stand_in(node, sequence.outside);
        closed
    }

    /// A refused comparison of the result: what the statements opened
    /// ends, and the refusal is the answer.
    fn refusing(mut self, check: &mut Typing<'s>, refusal: Refusal) -> Refusal {
        let _ = Self::closed(check, self.node, &mut self.sequence, &mut Vec::new());
        refusal
    }
}

impl GoesOn for SequenceEnds {
    type Step = Typed;

    fn go_on<'s>(self, check: &mut Typing<'s>) -> Rule<Typed> {
        self.ended(check)
    }

    fn refused<'s>(self, check: &mut Typing<'s>, refusal: Refusal) -> Rule<Typed> {
        Err(self.refusing(check, refusal))
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for SequenceEnds {}

/// The fields of a record type, for whoever reads their names.
#[derive(Debug)]
pub struct Fields {
    pub count: usize,
    /// The binders of the tuple type, or of the constructor with the
    /// parameters of the type given, which come before its fields; none
    /// for a constructor with no binder.
    pub telescope: Option<Telescope>,
    /// Whether the type is a tuple type, and not a `type`.
    pub of_tuple: bool,
    /// The constructor among those of its `type`; the only one for a
    /// tuple type.
    pub constructor: ConstructorNumber,
}

/// What a driver answers for a binder of a function type or of a tuple
/// type: its name, its mark, and its type typed.
#[derive(Debug)]
pub struct BinderPart {
    pub name: Option<Name>,
    pub mark: Option<Class>,
    /// Whether its type is written `constant T`: a key.
    pub constant: bool,
    pub type_: Typed,
}

/// What a binder writes for a call that leaves it out: nothing, `= _`,
/// or a default typed, which has the type of the binder.
#[derive(Debug)]
pub enum DefaultPart {
    Written,
    Found,
    Given(Typed),
}

/// A statement of a sequence of a finished term, with nothing borrowed.
enum Statement {
    Bind {
        type_: Term,
        mark: Option<Class>,
        constant: bool,
        value: Term,
    },
    Open {
        value: luminus_terms::Inferable,
        count: usize,
    },
    /// A case whose rest is the rest of the sequence, read again from
    /// its place (`case_read`): the constructor of its rest and how many
    /// names that binds.
    Case {
        constructor: ConstructorNumber,
        count: usize,
    },
    Join {
        type_: Term,
        value: Term,
        order: Option<Vec<u32>>,
    },
    /// A join point whose body is the rest of the sequence: its value is
    /// the entry.
    Label { type_: Term, entry: Term },
}

/// A case of a finished term, read with nothing borrowed
/// (`Check::case_read`).
struct CaseRead {
    scrutinee: luminus_terms::Inferable,
    motive: Term,
    own: Vec<ConstructorNumber>,
    default: bool,
    respects: bool,
}

/// A refusal of a rule, as the error of whoever drives it.
pub fn refusal<E: From<Refusal>>(wrong: Wrong) -> E {
    Refusal::Wrong(wrong).into()
}

impl<'s> Typing<'s> {
    /// The fields of the constructor of that number of a type: a field of
    /// a variant in a cell is a field of the constructor its address
    /// names (`language/memory.md`, A variant in a cell). A record has
    /// its one, 0. None where the type has no constructor of that number.
    /// O(1) beside `record`.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound.
    pub(crate) fn record_at_constructor(
        &mut self,
        type_: Value,
        constructor: ConstructorNumber,
    ) -> Rule<Option<Record>> {
        Ok(self
            .record_told(type_, Told::Constructor(constructor))?
            .map(|(record, _)| record))
    }

    /// The fields of a type that must be a record.
    pub(crate) fn record_or_refuse(&mut self, type_: Value) -> Rule<Record> {
        // `record` passes the wait up, so none is no record.
        self.record(type_)?.ok_or_else(|| Wrong::NotARecord.into())
    }

    /// A telescope over the binders of another, with a frame of its own,
    /// given what the other was given.
    ///
    /// # Errors
    ///
    /// `Malformed` where a value the other was given is gone.
    pub fn telescope_anew(&mut self, other: &Telescope) -> Result<Telescope, Wrong> {
        self.telescope_from(other, other.given)
    }

    /// A telescope over the binders of another, with a frame of its own,
    /// given the first `given` values the other was given. A frame is
    /// given each value once, so a value read in an environment of it is
    /// the one value of its term there (`Region::suspended`): a walk over
    /// the binders of a telescope walks a telescope of its own, and none
    /// is copied.
    pub(crate) fn telescope_from(
        &mut self,
        other: &Telescope,
        given: u32,
    ) -> Result<Telescope, Wrong> {
        let mut again = Telescope {
            frame: self
                .state_mut()
                .values()
                .frame(other.outside, other.count as usize),
            given: 0,
            ..*other
        };
        for at in 0..given.min(other.given) {
            let value = self
                .state()
                .region()
                .frame_value(other.frame, at)
                .ok_or(Wrong::malformed())?;
            self.give(&mut again, value)?;
        }
        Ok(again)
    }

    /// The type of the next binder, under the values given so far, as
    /// the type its argument is asked at.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn parameter_expected(&mut self, telescope: &Telescope) -> Result<Expected, Wrong> {
        let parameter = self.parameter(telescope)?;
        Ok(self.expected(parameter))
    }

    /// Whether a type found fits the type expected: it is that type at
    /// levels as low or lower, a function type by its result
    /// (`language/theory.md`, Universes). A question whose asker takes its
    /// answer at once: where the comparison is blocked, the answer holds
    /// it, and its asker goes on from the pairs (`Fitted::answered`). A
    /// rule compares by `fit_or_waits` and answers its driver that it
    /// waits.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level` where the levels refuse.
    pub fn fits(&mut self, found: Value, expected: Value) -> Rule<Fitted<()>> {
        let waiting = match self.fit_or_waits(found, expected)? {
            Compared::Holds => Vec::new(),
            Compared::Waits(blocked, comparison) => vec![(blocked, comparison)],
        };
        Ok(Fitted::new((), waiting, false))
    }

    /// Whether a type found fits the type expected, as `fits`, where the
    /// comparison is not blocked; where it is, the pairs and the two
    /// types, for whoever goes on from them (`fitted_after`).
    pub(crate) fn fit_or_waits(&mut self, found: Value, expected: Value) -> Rule<Compared> {
        let levels = self.levels_mark();
        let comparison = self.comparison_to_fit(found, expected);
        match self.conversion_fit(found, expected)? {
            Conversion::Blocked(blocked) => Ok(Compared::Waits(blocked, comparison)),
            answer @ (Conversion::Equal | Conversion::Apart(_)) => {
                let refused = self.levels_refused_since(levels);
                self.fitted_after(comparison, answer, refused)?;
                Ok(Compared::Holds)
            }
        }
    }

    /// Whether a value of a type found stands where a type is expected.
    /// Where a marked sort is expected of a type, the type belongs to it
    /// by its class, which is no conversion (`language/theory.md`, rule 2
    /// of Rules): `value` answers the type. Any other pair is compared as
    /// `fits` compares it. Where the comparison is blocked, the answer is
    /// the pairs and the two types, which a rule that is a value hands to
    /// its driver (`Waiting`) with nothing done that it must undo.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level` where the levels refuse, and what `value`
    /// refuses.
    // tidy(as_it_stands): a sort found at a sort expected is read by its levels; any other pair, an
    // unknown among them, goes to the comparison, which waits on it (`fit_or_waits`)
    pub(crate) fn has_type_or_waits<E: From<Refusal>>(
        &mut self,
        found: Value,
        expected: Value,
        value: impl FnOnce(&mut Self) -> Result<Value, E>,
    ) -> Result<Compared, E> {
        let sorts = (
            self.weak_head(found).map_err(refusal)?,
            self.weak_head(expected).map_err(refusal)?,
        );
        let (Some((_, found_level)), Some((sort, expected_level))) = (
            sorts.0.as_it_stands().sort_parts(),
            sorts.1.as_it_stands().sort_parts(),
        ) else {
            return Ok(self.fit_or_waits(found, expected)?);
        };
        if !self
            .levels_at_most(found_level, 0, expected_level)
            .map_err(refusal)?
        {
            return Err(refusal(Wrong::Level));
        }
        if let Some(sort) = sort {
            let type_ = value(self)?;
            self.oblige(Obligation::Belongs { type_, sort })
                .map_err(refusal)?;
        }
        Ok(Compared::Holds)
    }

    /// The rule of a type: the type of what stands as a type is a sort.
    /// The answer is the level the sort stands at.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown the type waits on.
    pub(crate) fn is_sort(&mut self, type_: Value) -> Rule<Found> {
        match self.settled_head(type_)?.sort_parts() {
            Some((_, level)) => Ok(level),
            None => Err(Wrong::NotAType.into()),
        }
    }

    /// The rule of `constant e` written where a value is, as no head of
    /// the type of a binder or of a result: it computes `e`, which is no
    /// type (`language/values.md`, Constants and keys, Grammar). Owed of
    /// the type of `e`, which a later part of the statement may fix: it
    /// is judged where that type is known (`Obligation::Computed`), and
    /// the term written is the same either way.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn computes_no_type(&mut self, type_: Value) -> Result<(), Wrong> {
        self.oblige(luminus_count::log::Obligation::Computed { type_ })
    }

    /// The rule of a sort: a type of the class it states, one level
    /// above its own (`level.rs`). A sort written has a site of its own,
    /// but one at the lowest level (`lowest`), which names no level.
    ///
    /// # Errors
    ///
    /// `Malformed` where the node read is no sort.
    pub fn sort(&mut self, node: Fresh, class: Option<Class>, lowest: bool) -> Rule<Typed> {
        let site = match Typing::<'s>::existing(node) {
            Some((term, _)) => match self.work().form(term) {
                Form::Sort(_, site) => site,
                Form::Variable(_)
                | Form::Mention(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
            },
            None if lowest => None,
            None => Some(self.new_site()?),
        };
        let type_ = self.type_of_sort(site)?;
        Ok(self.typed(node, type_, None, |builder| {
            builder.sort(class, site).term()
        }))
    }

    /// The rule of a mention of a member: of the type it is declared at,
    /// read at a site of its own where its block has levels, and none
    /// where it is of the block in work or of a block with none.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub fn mention(&mut self, node: Fresh, target: Target) -> Rule<Typed> {
        let site = match Typing::<'s>::existing(node) {
            Some((term, _)) => match self.work().form(term) {
                Form::Mention(_, site) => site,
                Form::Variable(_)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
            },
            None => match target {
                Target::Own(_) => None,
                Target::Imported(import) => {
                    let (block, _) = luminus_terms::Imports::imported(self.work(), import);
                    match block.has_levels() {
                        true => Some(self.new_site()?),
                        false => None,
                    }
                }
            },
        };
        let type_ = self.mention_type(target, site)?;
        // What may not end the member holds stands where the mention is
        // taken (`holds.rs`).
        let root = self.state().root();
        let global = self.evaluating(|machine, work| machine.resolve(work, root, target));
        let function = self.settled_head(type_)?.function_type().is_some();
        let holding = self.mention_holds(target, global, function);
        let typed = self.typed(node, type_, holding, |builder| {
            builder.mention(target, site).term()
        });
        Ok(typed)
    }

    /// The type of a mention of a member at a site of the block in work.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub(crate) fn mention_type(&mut self, target: Target, site: Option<Site>) -> Rule<Value> {
        let root = self.state().root();
        let mention =
            self.evaluating(|machine, work| machine.mention_of(work, root, target, site))?;
        let global = mention.global();
        let type_ = self.evaluating(|machine, work| machine.declared_type(work, mention))?;
        if !self.position_here().erased()
            && let Some(closure) = self.settled_head(type_)?.function_type()
        {
            let node = self.state().region()[closure];
            // A declared type is closed before it is mentioned, so its
            // kind waits on no unknown.
            match self.kind_read(node) {
                Ok(Kind::Erased) => self.erased_mention(),
                Ok(_) | Err(Refusal::Stuck(_)) => {}
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong.into()),
            }
        }
        // A declared value whose name holds it erased is mentioned where
        // nothing runs.
        if !self.position_here().erased()
            && let Some((_, Some(mark), _, _, _, _)) = self
                .state()
                .declaration(self.work(), global)
                .and_then(Declaration::external)
            && matches!(
                self.held(Some(mark), type_, Held::Linear),
                Ok(Held::Ghost) | Err(Refusal::Stuck(_))
            )
        {
            self.erased_mention();
        }
        // The static cell stands only as the whole value of a definition
        // at the top level, called or not.
        if self.known_name(global) == Some(luminus_terms::Known::StaticCell) {
            self.static_mentioned();
        }
        match self.mention_runs(global) {
            Ok(()) | Err(Refusal::Stuck(_)) => {}
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong.into()),
        }
        self.mention_in_cycle(global);
        Ok(type_)
    }

    /// The rule of a projection: the type of the value is a record with
    /// that field, and the projection has the type of the field under the
    /// fields before it, each the projection of the value. The answer is
    /// that type and the field as a value. The value is what the driver
    /// walked as `subject`: where it is a local, the use is of that field
    /// of it alone. O(the fields before it).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn projection(
        &mut self,
        node: Fresh,
        value: Typed<Inferable>,
        subject: &Subject,
        field: u32,
    ) -> Rule<Typed> {
        let holding = self.take_passing(&value)?;
        let value_type = value.type_();
        let whole = self.value(&value)?;
        let (mark, type_) = self.field_type(value_type, whole, field)?;
        // A field of a proof is read only where it is a proposition.
        if self.is_proposition(value_type)? && !self.is_proposition(type_)? {
            return Err(Wrong::Fault(luminus_work::run::FaultKind::DataOutOfProof).into());
        }
        self.names_its_value(subject)?;
        // A capture is a path: what a lambda took of a local by a path
        // written is the field read of it. A path is a variable or a
        // projection of one, by its term: a value that only comes to a
        // path, `{ q = pair; q }`, took the local whole.
        if self.written_path(value.term().term()) {
            self.capture_narrowed(subject.raised(), field);
        }
        self.take_subject(
            subject,
            SubjectKind::Project {
                whole: value_type,
                field,
                type_,
                mark,
            },
        );
        let part = self.here(&value);
        let holding = self.field_holds(holding, field)?;
        let typed = self.typed(node, type_, holding, |builder| {
            builder.projection(part, field).term()
        });
        Ok(typed)
    }

    /// Whether a term is a path written: a variable, or a projection of
    /// a path. O(the projections).
    fn written_path(&self, mut term: luminus_terms::Term) -> bool {
        loop {
            match self.work().form(term) {
                Form::Variable(_) => return true,
                Form::Projection { value, .. } => term = value.term(),
                Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return false,
            }
        }
    }

    /// Opens the frame of a sequence that binds `slots` names, inside an
    /// environment. O(1) in time, and one slot of the region for each
    /// name.
    pub(crate) fn names(&mut self, environment: Environment, slots: usize) -> Names {
        let frame = self.state_mut().values().frame(environment, slots);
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
        let binding = self.state_mut().values().binding(type_, value);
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
        if let Ok(sequence) = sequence.open(self) {
            self.room_in(&mut sequence.names, names);
        }
    }

    pub(crate) fn room_in(&mut self, sequence: &mut Names, names: usize) {
        if sequence.left() < names {
            let slots = (2 * sequence.slots as usize).max(names);
            *sequence = self.names(sequence.inside(), slots);
        }
    }

    pub(crate) fn give_value(
        &mut self,
        sequence: &mut Names,
        value: impl Into<Value>,
    ) -> Result<(), Wrong> {
        if sequence.given == sequence.slots {
            return Err(Wrong::malformed());
        }
        self.state_mut()
            .values()
            .give_in_frame(sequence.frame, sequence.given, value);
        sequence.given += 1;
        Ok(())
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
        let environment = self.work().environment(node);
        let sequence = Sequence {
            outside: environment,
            names: self.names(environment, slots),
            expected,
            from_here: None,
            owes: false,
            writes: Typing::<'s>::existing(node).is_none(),
            written: Statements::default(),
            opened: Vec::new(),
            depth: self.work().depth(),
            held: None,
            opened_at: {
                let raised = self.raised();
                raised.counts()
            },
        };
        InAttempt::made(self, sequence)
    }

    /// The rule of a type a driver reads for its value alone, as
    /// `decide(P)` reads `P` (`language/values.md`, Deciding a
    /// proposition): walked in an erased position, so nothing of it runs,
    /// and taken there. Its term stands nowhere in the block: the driver
    /// writes what it finds from the value, and the rules check that.
    /// Its first step: the position is entered, and the driver walks the
    /// type there and answers it (`ReadingType::answer`).
    pub fn read_type(&mut self) -> InAttempt<ReadingType> {
        self.enter_type();
        InAttempt::made(self, ReadingType { entered: () })
    }

    /// The rule of a statement that binds one name: its type, where it
    /// writes one, is a type, and its value has that type; the name is a
    /// binding of that type and value from the next statement on. Its
    /// steps: the type, where the statement writes one, walked in the
    /// position `bind_type` entered (`DeclaringBinding::answer`); the
    /// value, walked in the position of the name and compared with the
    /// type (`Binding::answer`); then the name bound in the sequence
    /// (`Valued::bound`). So a driver may bind other names of the
    /// sequence in front of this statement while it walks the value, and
    /// only the last step reads the sequence, which the driver holds.
    ///
    /// The value stands where the name holds it, by the mark of the
    /// statement and the class of the type. Where the value is, or runs,
    /// a call that is no term, the name is a new value, known by its type
    /// alone (`language/syntax.md`, Blocks). The value of a `constant`
    /// is one the checker computes (`constant.rs`), and its name is
    /// closed.
    pub fn bind_type(
        &mut self,
        node: Fresh,
        mark: Option<Class>,
        constant: bool,
    ) -> InAttempt<DeclaringBinding> {
        let inside = self.work().environment(node);
        self.enter_type();
        let declaring = DeclaringBinding {
            inside,
            mark,
            constant,
            of: std::marker::PhantomData,
        };
        InAttempt::made(self, declaring)
    }

    /// The term of a part of a statement, as it stands where the statement
    /// does, `under` more binders of the statement's own names: taken from
    /// where the sequence says the statement stands, so that no binder the
    /// writer opened since, its own name's included, raises it too far.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was made under more binders than that.
    pub(crate) fn statement_part<C: luminus_terms::Checkable>(
        &mut self,
        at: StatementAt,
        under: u32,
        typed: &Typed<C>,
    ) -> Result<C, Wrong> {
        let made = (typed.made.depth, typed.made.environment);
        self.statement_term(at, under, typed.term, made, typed.type_)
    }

    /// A term written where the writer stands, as it stands where a
    /// statement does: the type a statement states, written back.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the writer stands under more binders than that.
    pub(crate) fn statement_written(
        &mut self,
        at: StatementAt,
        term: luminus_terms::Term,
        type_: Value,
    ) -> Result<luminus_terms::Term, Wrong> {
        self.statement_written_under(at, 0, term, type_)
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
        let writing = self.work_mut();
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
        let Some((term, unknown)) = self.work_mut().raise_to(written, depth, at.0.deeper(under))
        else {
            return Err(Wrong::Misplaced);
        };
        if let Some(unknown) = unknown {
            self.give_part(unknown, type_, environment);
            self.made_as(unknown, luminus_work::entries::MadeAs::Raised);
        }
        Ok(term)
    }

    /// Opens, in the writer, the binder of the next name of a sequence a
    /// rule writes, and stands the writer inside it: the name, which the
    /// statement that binds it carries (`luminus_terms`, `Bound`).
    // tidy(as_it_stands): the value at the level of a name of the sequence, which its statement
    // gave: the local whose level the writer sets where it is one
    pub(crate) fn named_in(
        &mut self,
        sequence: &mut Sequence,
        name: Option<Name>,
    ) -> (luminus_terms::Variable, Option<Name>) {
        // The name the writer binds is the value at its level inside the
        // sequence, given already.
        let level = self.work().depth().next_binder();
        let named = self.state().region().at_level(sequence.inside(), level);
        let variable = self.work_mut().bind_new();
        if let Some(local) = named.and_then(|named| named.as_it_stands().local()) {
            self.state_mut().values().set_level(local, variable.level());
        }
        sequence.written.bound += 1;
        self.work_mut().stand_in(Fresh::NEW, sequence.inside());
        (variable, name)
    }

    /// Opens, in the writer, the binder of a local, which keeps the level
    /// of the binder (`Check::level_in`). O(1).
    pub(crate) fn bind_local(
        &mut self,
        node: Fresh,
        local: Option<Local>,
    ) -> Option<luminus_terms::Variable> {
        let variable = self.work_mut().bind(node)?;
        if let Some(local) = local {
            let level = variable.level();
            self.state_mut().values().set_level(local, level);
        }
        Some(variable)
    }

    /// The name of a statement: a binding of the value, a binding that
    /// leans on members not decided yet, or a new value.
    pub(crate) fn name_value(
        &mut self,
        sequence: &mut Names,
        (mark, constant, entry): (Option<Class>, bool, luminus_count::log::Entry),
        type_: Value,
        value: Value,
        verdict: Verdict,
        members: &[luminus_work::entries::Leaned],
    ) -> Result<Local, Wrong> {
        let name = match verdict {
            Verdict::NoTerm => {
                let variable = self.state_mut().values().local(type_);
                self.give_value(sequence, variable)?;
                variable
            }
            Verdict::Term | Verdict::Undecided => self.give_name(sequence, type_, value)?,
        };
        if verdict == Verdict::Undecided {
            self.typing_memos.lean(name, members);
        }
        if constant {
            self.bound_constant(name);
        } else {
            self.bound_to(name, mark, entry);
        }
        Ok(name)
    }

    /// The rule of a statement that opens a value: the type of the value
    /// is a record of `count` fields, and each name is a binding of the
    /// type of its field, under the names before it, whose value is that
    /// field of the value. Each name is `names` at its field, and the
    /// answer is the bindings, in the order of the fields. The value is what the driver walked as `subject`, and each
    /// name holds its field as the value holds it. Opening a local, or a
    /// field of one, uses nothing of it: a name is that field of it, used
    /// where the name is, and a field no name takes stays in it, reached
    /// by its path (`language/syntax.md`, Patterns). A proof with a field
    /// that is no proposition is opened only where the type expected of
    /// the sequence is a proposition: where the sequence has none yet, it
    /// owes that, asked when it ends. O(the fields).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, `DataOutOfProof`, and the unknown the
    /// type waits on.
    pub fn open_statement(
        &mut self,
        sequence: &mut InAttempt<Sequence>,
        value: Typed<luminus_terms::Inferable>,
        subject: &Subject,
        names: &[Option<Name>],
    ) -> Rule<Vec<Local>> {
        let sequence = sequence.open(self)?;
        let count = names.len();
        // A statement that opens a value takes what holds a frame mark:
        // its names are the mark and what goes with it.
        self.take_frame(&value, true)?;
        let value_type = value.type_();
        let whole = self.value(&value)?;
        let mut record = self.record_or_refuse(value_type)?;
        if record.fields() as usize != count {
            return Err(Wrong::FieldCount.into());
        }
        self.names_its_value(subject)?;
        let taken = self.take_subject(subject, SubjectKind::Opened { type_: value_type });
        // A proof with a field that is no proposition is taken apart
        // only where a proof is expected (rule 4 of Rules): the type
        // expected of the sequence is then a proposition.
        // A type that waits on an unknown is asked when it is known.
        let expected = match sequence.expected() {
            Some(expected) if self.waits_on(expected.type_())?.is_none() => Some(expected.type_()),
            _ => None,
        };
        let of_proof = self.is_proposition(value_type)?;
        let into_data = of_proof
            && match expected {
                Some(expected) => !self.is_proposition(expected)?,
                None => false,
            };
        self.room_in(&mut sequence.names, count);
        // Its value stands before its names; the statement is written
        // once they are bound.
        let written = match sequence.writes {
            true => Some(self.statement_part(sequence.next_at(), 0, &value)?),
            false => None,
        };
        // A variable with no value is opened into variables, and is
        // defined as their constructor to the end of the sequence: a
        // path of it then reads what a branch learns of its names
        // (`language/syntax.md`, Refinement).
        let variable = match self.settled_forced(whole)?.head() {
            SettledHead::Local(local)
                if self.state().region()[local].value().is_none() && record.telescope.is_some() =>
            {
                Some(local)
            }
            SettledHead::Sort(..)
            | SettledHead::FunctionType(_)
            | SettledHead::Function(_)
            | SettledHead::Rigid(_)
            | SettledHead::Constructed(_)
            | SettledHead::TupleType(_)
            | SettledHead::Tuple(_)
            | SettledHead::Local(_)
            | SettledHead::Neutral(_)
            | SettledHead::Over(_)
            | SettledHead::Literal(_) => None,
        };
        let mut bindings = Vec::with_capacity(count);
        let mut named = Vec::with_capacity(count);
        for (field, &name) in names.iter().enumerate() {
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::malformed().into());
            };
            let mark = self.next_binder(telescope)?.mark;
            let type_ = self.parameter(telescope)?;
            if of_proof && (into_data || expected.is_none()) && !self.is_proposition(type_)? {
                if into_data {
                    return Err(Wrong::Fault(luminus_work::run::FaultKind::DataOutOfProof).into());
                }
                sequence.owes = true;
            }
            let binding = match variable {
                Some(_) => {
                    let named = self.state_mut().values().local(type_);
                    self.give_value(&mut sequence.names, named)?;
                    named
                }
                None => {
                    let projected = self
                        .evaluating(|machine, work| machine.project(work, whole, field as u32))?;
                    self.give_name(&mut sequence.names, type_, projected)?
                }
            };
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::malformed().into());
            };
            self.give(telescope, binding)?;
            bindings.push(binding);
            named.push(self.named_in(sequence, name));
            match variable {
                // A name opened out of a variable is a piece of it.
                Some(_) => self.bound_out_of(binding, mark, (taken, field as u32), whole),
                None => self.bound(binding, mark, taken, field as u32),
            }
        }
        if let Some(value) = written {
            sequence.push_written(luminus_terms::Bound::Open {
                value,
                names: named,
            });
        }
        if let (Some(local), Some(telescope)) = (variable, &record.telescope) {
            let given = self.given(telescope);
            let built = match record.constructor {
                Some(constructor) => self.evaluating(|machine, work| {
                    machine.member_at(
                        work,
                        crate::value::RigidNode::new(constructor.mention(), Some(given)),
                    )
                })?,
                None => self.state_mut().values().tuple(given),
            };
            let before = self.state().region().refined();
            self.refine_local(local, built);
            sequence.opened.push(Opened::Refined(before));
        }
        Ok(bindings)
    }

    /// The end of a sequence: its result, at the type expected of the
    /// sequence where one is, and then what the statements that took a
    /// value apart learned ends, and what the sequence owes is asked of
    /// its type. The node holds the statements and the result. A rule of
    /// one step: the sequence typed, or that the comparison of the result
    /// waits (`Next::Waits`), with what the statements learned still in
    /// force, since the comparison is asked under it.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, `DataOutOfProof`, and the unknown the type
    /// waits on.
    pub fn sequence_ends(
        &mut self,
        node: Fresh,
        sequence: InAttempt<Sequence>,
        result: Typed,
    ) -> Rule<Next<SequenceEnds>> {
        let mut sequence = sequence.taken(self)?;
        // A part bound in front was counted as bound for the statement it
        // stood in; the sequence, as a part of what holds it, gives what
        // those parts hold.
        if let Some(held) = sequence.held.take() {
            let SequenceHeld {
                mut holds,
                reserved,
            } = *held;
            // A statement reserved holds what its part gave, or leans on
            // the statement where its part is not walked yet.
            for unknown in reserved {
                match self.entries().verdicts.get(&unknown) {
                    Some((verdict, members)) => holds.join(*verdict, members),
                    None => holds.join(
                        Verdict::Undecided,
                        &[luminus_work::entries::Leaned::Reserved(unknown)],
                    ),
                }
            }
            self.gives(&holds);
            self.sequence_holds(false);
        }
        let ends = SequenceEnds {
            node,
            sequence,
            result,
        };
        // The result is of the type expected of what follows the last
        // statement that changed it.
        let Some(expected) = ends.sequence.expected() else {
            return ends.ended(self).map(Next::Step);
        };
        self.asked_at(expected)?;
        if ends.result.type_() == expected.type_() {
            return ends.ended(self).map(Next::Step);
        }
        // The result is compared under what the statements learned.
        let compared = self.has_type_or_waits(ends.result.type_(), expected.type_(), |check| {
            check.value(&ends.result).map_err(Refusal::from)
        });
        match compared {
            Ok(Compared::Holds) => ends.ended(self).map(Next::Step),
            Ok(Compared::Waits(blocked, comparison)) => Ok(Next::Waits(Box::new(Waiting::new(
                ends, blocked, comparison,
            )))),
            Err(refusal) => Err(ends.refusing(self, refusal)),
        }
    }

    /// What a sequence that opened a proof with a field of data owes,
    /// once its type is known: the type is a proposition (rule 4 of
    /// Rules).
    ///
    /// # Errors
    ///
    /// `DataOutOfProof`, and the unknown the type waits on.
    pub(crate) fn gives_a_proof(&mut self, type_: Value) -> Rule<()> {
        if self.is_proposition(type_)? {
            Ok(())
        } else {
            Err(Wrong::Fault(luminus_work::run::FaultKind::DataOutOfProof).into())
        }
    }

    /// The field of that number of a value of a record, as a value: the
    /// field itself where the value is written with its fields, and the
    /// field that waits on it otherwise. Nothing is counted: whoever
    /// looks for a hypothesis among the fields of what is in scope reads
    /// them so.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn field_of(&mut self, value: Value, field: u32) -> Result<Value, Wrong> {
        Ok(self.evaluating(|machine, work| machine.project(work, value, field))?)
    }

    /// The fields of a type, where it is a record.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub fn fields(&mut self, type_: Value) -> Rule<Option<Fields>> {
        Ok(self.record(type_)?.map(|record| Fields {
            count: record.fields() as usize,
            telescope: record.telescope,
            of_tuple: record.constructor.is_none(),
            constructor: ConstructorNumber::ONLY,
        }))
    }

    /// The fields of a value of a type by its constructor
    /// (`record_by_constructor`): what a path through a field reads, where a
    /// record is a value of one constructor, a value of several is the one
    /// a branch knows, and a `type` with an index is the one its indices
    /// leave.
    ///
    /// # Errors
    ///
    /// The unknown the type or an index waits on, and the bound.
    pub fn fields_by_constructor(
        &mut self,
        type_: Value,
        value: Option<Value>,
    ) -> Result<Option<Fields>, Refusal> {
        Ok(self
            .record_by_constructor(type_, value)?
            .map(|(record, constructor)| Fields {
                count: record.fields() as usize,
                telescope: record.telescope,
                of_tuple: record.constructor.is_none(),
                constructor,
            }))
    }

    /// The fields of the constructor of that number of a type, as
    /// `fields_by_constructor` gives them: a variant in a cell started at
    /// a constructor its shell keeps (`language/memory.md`, A variant in
    /// a cell). None where the type has no such constructor.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound.
    pub fn fields_at_constructor(
        &mut self,
        type_: Value,
        constructor: ConstructorNumber,
    ) -> Result<Option<Fields>, Refusal> {
        Ok(self
            .record_at_constructor(type_, constructor)?
            .map(|record| Fields {
                count: record.fields() as usize,
                telescope: record.telescope,
                of_tuple: record.constructor.is_none(),
                constructor,
            }))
    }

    /// The type of a term whose type the rules find (`luminus_terms`,
    /// `inferable.rs`), of the block in work, in an environment whose
    /// values are variables. The part carries the record of its walk,
    /// which the rule that takes it places (`Check::part`), and is of the
    /// term's class.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn infer(&mut self, term: Inferable, environment: Environment) -> Rule<Typed<Inferable>> {
        Ok(self
            .infer_written(term.term(), environment)?
            .with_class(term))
    }

    /// The type of a term written already, of either class, as the
    /// driver of a finished term reads it where the rules find a type: a
    /// type, which a rule then asks to be one, or a part a rule reads by
    /// its form. A function and a tuple at its top are refused there
    /// (`checked_only`), and a sequence that takes a value apart where
    /// its statement asks the type of its sequence. The part carries the
    /// record of its walk, as `infer` gives it.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn infer_written(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        Self::part(self, |check| check.walk_inferred(term, environment, None))
    }

    /// `infer` of the declared type `signature` awaits, a function type
    /// as written: its rule is given the signature
    /// (`termination.rs`, `AwaitedSignature`). A type of another form is
    /// no signature, and is walked as `infer` walks it.
    ///
    /// # Errors
    ///
    /// As `infer`.
    pub(crate) fn infer_signature(
        &mut self,
        term: Term,
        environment: Environment,
        signature: AwaitedSignature,
    ) -> Rule<Typed> {
        let signature = match self.work().form(term) {
            Form::FunctionType { .. } => Some(signature),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        };
        Self::part(self, |check| {
            check.walk_inferred(term, environment, signature)
        })
    }

    fn walk_inferred(
        &mut self,
        term: Term,
        environment: Environment,
        signature: Option<AwaitedSignature>,
    ) -> Rule<Typed> {
        let closed = self.work().is_closed(term);
        let key = (
            term,
            if closed {
                Environment::EMPTY
            } else {
                environment
            },
        );
        // A term that is counted is walked where it stands: the type
        // found for it elsewhere says nothing of its uses here. Nor where
        // a mention of a local it names would be a capture of a lambda
        // around, which is logged erased or not (`language/syntax.md`,
        // What no lambda captures).
        // A signature's rule is walked, since it binds the parameters.
        if signature.is_none()
            && self.position_here().erased()
            && (closed || !self.may_capture_here())
            && self.limits().tuning.shortcuts.types
            && let Some(kept) = {
                let (memos, work) = self.memos_and_writer();
                memos
                    .types
                    .get(key, |unknown| work.solution(unknown).is_none())
            }
        {
            // Only a part that holds nothing is kept (below).
            let type_ = self.state_mut().values().answer(kept);
            return Ok(self.found(term, environment, type_, None));
        }
        let start = self.reading_starts();
        let logged = self.logged_so_far();
        let typed = match signature {
            Some(signature) => self.nested(|check| {
                check
                    .infer_function_type_levels(term, environment, None, Some(signature))
                    .map(|(typed, _)| typed)
            })?,
            None => self.nested(|check| check.infer_form(term, environment))?,
        };
        // A part that holds what may not end says so where it is taken,
        // which a type found elsewhere would not; and a walk that logged
        // something, a capture of a lambda inside it or the tokens of a
        // tracked function's body, logs it again wherever it stands.
        if typed.holding().is_none() && self.logged_so_far() == logged {
            let reads = self.reads_since(start);
            self.keep_type(key, typed.type_(), reads);
        }
        Ok(typed)
    }

    /// A term the driver read, of the type a rule found for it, and what
    /// it holds that may not end.
    fn found(
        &mut self,
        term: Term,
        environment: Environment,
        type_: Value,
        holding: Option<Box<crate::kernel::termination::holds::Holding>>,
    ) -> Typed {
        self.typed(Self::read_node(term, environment), type_, holding, |_| term)
    }

    /// Why the driver of a finished term finds no type for a term of this
    /// form, but checks it against one: a function and a tuple, whose
    /// binders and fields a type gives. A block read from bytes may hold
    /// one where a term that infers stands (`luminus_terms`,
    /// `inferable.rs`). O(1).
    fn checked_only(form: &Form<'_, Unknown>) -> Option<Wrong> {
        match form {
            Form::Function { .. } => Some(Wrong::FunctionUnexpected),
            Form::Tuple { .. } => Some(Wrong::TupleUnexpected),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        }
    }

    /// A term written where the rules infer, of that class (`luminus_terms`,
    /// `inferable.rs`), for a writer that has no type at hand to bind one
    /// that only checks with. O(the statements of the sequences down its
    /// results).
    ///
    /// # Errors
    ///
    /// Where it only checks, as `infer` refuses it: `FunctionUnexpected`
    /// and `TupleUnexpected` for a function and a tuple at its top, and
    /// `SequenceUnexpected` for a sequence that takes a value apart.
    // tidy(decides inferable): the class of a term a writer wrote where the rules infer, refused as
    // `infer` refuses it where no type is at hand to bind it with
    pub(crate) fn inferring_term(&self, term: Term) -> Result<Inferable, Wrong> {
        self.work().inferable(term).map_err(|term| {
            Self::checked_only(&self.work().form(term)).unwrap_or(Wrong::SequenceUnexpected)
        })
    }

    fn infer_form(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let node = Self::read_node(term, environment);
        let form = self.work().form(term);
        if let Some(wrong) = Self::checked_only(&form) {
            return Err(wrong.into());
        }
        match form {
            Form::Projection { .. } => self.infer_projection(term, environment),
            Form::Primitive { primitive, .. } => match primitive {
                Primitive::FieldAddress { .. } => self.infer_field(term, environment),
                Primitive::Cut { .. } | Primitive::CutThrough { .. } => {
                    self.infer_cut(term, environment)
                }
                Primitive::Mend { .. } | Primitive::MendThrough { .. } => {
                    self.infer_mend(term, environment)
                }
                Primitive::Array { .. } | Primitive::RepeatedArray { .. } => {
                    self.infer_array(term, environment)
                }
                Primitive::Sized { .. } => self.infer_sized(term, environment),
                Primitive::View { .. } => self.infer_view(term, environment),
                Primitive::Viewed { .. } => self.infer_viewed(term, environment),
                Primitive::Tag { .. } => self.infer_tag(term, environment),
            },
            Form::Cast { .. } => self.infer_cast(term, environment),
            Form::Ap { .. } => self.infer_ap(term, environment),
            Form::Decided { .. } => self.infer_decided(term, environment),
            Form::Variable(index) => self.infer_variable(term, index, environment),
            Form::Mention(target, _) => self.mention(node, target),
            Form::Sort(class, site) => self.sort(node, class, site.is_none()),
            // A finished term holds no unknown; one of the block in work
            // has the type whoever runs the rules gave it.
            // Where it stands is the builder's, which answers its type.
            Form::Unknown { unknown, under: _ } => {
                let type_ = self.entries().type_of(unknown).ok_or(Wrong::malformed())?;
                Ok(self.found(term, environment, type_, None))
            }
            // Refused above (`checked_only`).
            Form::Function { .. } | Form::Tuple { .. } => Err(Wrong::malformed().into()),
            Form::TupleType { .. } => self.infer_tuple_type(term, environment),
            Form::Number { .. } | Form::List { .. } | Form::Offset { .. } => {
                self.infer_literal(term, environment)
            }
            Form::Match(..) => self.infer_case(term, environment),
            Form::Sequence { .. } => self.infer_sequence(term, environment),
            Form::FunctionType { .. } => self.infer_function_type(term, environment, None),
            Form::Application { .. } => self.infer_application(term, environment),
        }
    }

    /// The type of a number or of a list of a finished term: the type it
    /// states, which its rule checks it against. Evaluation reads the
    /// type as it is written, so the term of the type of a `Natural`
    /// is the mention of the `type`, and that of a list the `type`
    /// applied.
    #[inline(never)]
    fn infer_literal(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (stated, number, items) = match self.work().form(term) {
            Form::Number {
                type_,
                negative,
                magnitude,
            } => (type_, Some((negative, magnitude.to_vec())), Vec::new()),
            // More than a value by a closed number above zero: both are of
            // the `Natural`, and the number is written with no zero word
            // at its high end.
            Form::Offset { type_, by, rest } => {
                if by.last().is_none_or(|high| *high == 0) {
                    return Err(Wrong::malformed().into());
                }
                (type_, Some((false, Vec::new())), vec![rest])
            }
            Form::List { type_, items } => (type_, None, items.iter().collect()),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
        };
        self.enter_type();
        let sort = self
            .infer_written(stated, environment)
            .map(|typed| typed.type_());
        self.leave();
        self.is_sort(sort?)?;
        let type_ = self.evaluate(stated, environment)?;
        let root = self.state().root();
        let known = |check: &mut Self, term: Term| match check.work().form(term) {
            Form::Mention(target, _) => {
                let global = check.evaluating(|machine, work| machine.resolve(work, root, target));
                check.known_name(global)
            }
            Form::Variable(_)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        };
        let function = match self.work().form(stated) {
            Form::Application { function, .. } => Some(function),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        };
        let written = if known(self, stated) == Some(Known::Natural) {
            Written::Mention
        } else if function.is_some_and(|function| known(self, function.term()) == Some(Known::List))
        {
            Written::Applied
        } else {
            Written::Other
        };
        match number {
            Some((negative, magnitude)) => {
                let natural = self.numeric(type_)? == Numeric::Natural;
                if natural && written != Written::Mention {
                    return Err(Wrong::malformed().into());
                }
                if let [rest] = items[..] {
                    if !natural {
                        return Err(Wrong::malformed().into());
                    }
                    self.number_fits(type_, negative, &magnitude)?;
                    // The number holds what its rest holds, read at the
                    // whole number: the `.Successor`s it stands for write
                    // no fields to place it under, and a place nearer the
                    // root only refuses more.
                    let mut rest = self.check_term(rest, environment, type_)?;
                    let holding = rest.holding_taken();
                    return Ok(self.found(term, environment, type_, holding));
                }
                let expected = self.expected(type_);
                self.number(
                    Self::read_node(term, environment),
                    expected,
                    negative,
                    &magnitude,
                )
            }
            None => {
                if written != Written::Applied {
                    return Err(Wrong::malformed().into());
                }
                let expected = self.expected(type_);
                let step = self.list(Self::read_node(term, environment), expected, items.len())?;
                self.parts_driven(step, |check, position, expected| {
                    check.part_of(items[position], environment, expected)
                })
            }
        }
    }

    /// The type of an array of a finished term: the type it states,
    /// whose cells are the type it states of them.
    #[inline(never)]
    fn infer_array(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (type_, cells, items): (Term, Term, Result<Vec<Term>, Term>) =
            match self.work().form(term) {
                Form::Primitive {
                    type_,
                    primitive: Primitive::Array { cells_type, items },
                } => (type_, cells_type, Ok(items.iter().collect())),
                Form::Primitive {
                    type_,
                    primitive: Primitive::RepeatedArray { cells_type, item },
                } => (type_, cells_type, Err(item)),
                Form::Variable(_)
                | Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
            };
        let mut stated = [type_, cells].map(|_| Value::sort(None));
        self.enter_type();
        let walked = (|| {
            for (place, written) in [type_, cells].into_iter().enumerate() {
                let sort = self.infer_written(written, environment)?.type_();
                self.is_sort(sort)?;
                stated[place] = self.evaluate(written, environment)?;
            }
            Ok::<_, Refusal>(())
        })();
        self.leave();
        walked?;
        let expected = self.expected(stated[0]);
        let node = Self::read_node(term, environment);
        match items {
            Ok(items) => {
                let step = self.array(node, expected, stated[1], items.len())?;
                self.parts_driven(step, |check, position, expected| {
                    check.part_of(items[position], environment, expected)
                })
            }
            Err(item) => {
                let step = self.repeated_array(node, expected, stated[1])?;
                self.parts_driven(step, |check, _, expected| {
                    check.part_of(item, environment, expected)
                })
            }
        }
    }

    /// The type of a list of cells seen as an array, of a finished term.
    #[inline(never)]
    fn infer_sized(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive:
                Primitive::Sized {
                    cells,
                    proof,
                    statement,
                },
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.sized(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, expected| {
            let term = match part {
                SizedPart::Type => type_,
                SizedPart::Statement => statement.term(),
                SizedPart::Cells => cells.term(),
                SizedPart::Length => proof,
            };
            check.part_of(term, environment, expected)
        })
    }

    /// The type of a tuple type of a finished term. Each form that holds
    /// parts stands apart from the walk of the forms, as this one does,
    /// so that the frame of that walk holds the locals of no form: the
    /// walk nests once for each level of a term, and a build that is not
    /// optimized gives every arm of a `match` its own place in the frame.
    #[inline(never)]
    fn infer_tuple_type(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::TupleType { binders } = self.work().form(term) else {
            return Err(Wrong::malformed().into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let step = self.tuple_type(Self::read_node(term, environment), binders.len())?;
        self.binders_walked(step, &binders)
    }

    /// The driver of a finished term of a telescope of binders (`binders.rs`): each
    /// binder and its default as the finished term writes them. Its last
    /// step is the one after the last binder.
    fn binders_walked<E: Closing>(
        &mut self,
        mut step: BindersStep<E>,
        binders: &[Binder],
    ) -> Rule<E::Closed> {
        loop {
            step = match step {
                BindersStep::Binder(asking) => {
                    let binder = binders[asking.position()];
                    let part = self.binder(binder, asking.inside())?;
                    let asking = asking.answer(self, part)?;
                    let default = self.default(binder, asking.inside(), asking.expected())?;
                    asking.answer(self, default)?
                }
                BindersStep::Waits(waiting) => self.waited(*waiting)?,
                BindersStep::Closed(closed) => return Ok(closed),
            }
        }
    }

    /// The type of a variable of a finished term.
    #[inline(never)]
    // tidy(as_it_stands): a variable in scope, the local its binder made
    fn infer_variable(
        &mut self,
        term: Term,
        index: luminus_terms::Index,
        environment: Environment,
    ) -> Rule<Typed> {
        match self
            .state()
            .lookup(environment, index)?
            .as_it_stands()
            .local()
        {
            Some(local) => self.variable(Self::read_node(term, environment), local),
            None => Err(Wrong::malformed().into()),
        }
    }

    /// The rule of a variable: a local in scope, of the type of its
    /// binder, used where it stands. A run that writes writes the
    /// variable of the binder of the local, at the level it keeps
    /// (`Check::local_level`).
    ///
    /// # Errors
    ///
    /// `Malformed` where a run that writes has the local out of scope.
    pub fn variable(&mut self, node: Fresh, local: crate::value::Local) -> Rule<Typed> {
        let level = match Typing::<'s>::existing(node) {
            Some(_) => None,
            None => Some(self.local_level(local, None).ok_or(Wrong::malformed())?),
        };
        let type_ = self.mention_local(local);
        let environment = self.work().environment(node);
        self.captured(local, environment);
        let holding = self.local_holding(local);
        let mut typed = self.typed(node, type_, holding, |builder| {
            builder
                .at(level.expect("a node to write has the level of its local"))
                .term()
        });
        typed.made.frame = self.holds_frame(type_)?;
        Ok(typed)
    }

    /// The type of a sequence of a finished term where none is expected.
    #[inline(never)]
    fn infer_sequence(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (sequence, result) = self.statements(term, environment, None)?;
        let inside = sequence.inside();
        let result = self.infer_written(result, inside)?;
        let ended = self.sequence_ends(Self::read_node(term, environment), sequence, result)?;
        self.went_on(ended)
    }

    /// The type of a field of a value of a finished term.
    #[inline(never)]
    fn infer_projection(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Projection { value, field } = self.work().form(term) else {
            return Err(Wrong::malformed().into());
        };
        let subject = self.subject();
        let value = self.infer(value, environment)?;
        self.projection(Self::read_node(term, environment), value, &subject, field)
    }

    /// The type of the address of a field of a finished term.
    #[inline(never)]
    fn infer_field(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive:
                Primitive::FieldAddress {
                    constructor,
                    field,
                    address,
                },
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let at = self.infer_written(address.term(), environment)?;
        let field = crate::cells::FieldAt::new(constructor, field);
        let step = self.field_address(Self::read_node(term, environment), at, field)?;
        self.parts_driven(step, |check, _, _| check.infer_written(type_, environment))
    }

    /// The type of the address of a view of a finished term.
    #[inline(never)]
    fn infer_view(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive: Primitive::View { address, values },
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let values: Vec<Term> = values.iter().map(Inferable::term).collect();
        let at = self.infer_written(address.term(), environment)?;
        let step = self.view(Self::read_node(term, environment), at, values.len())?;
        self.parts_driven(step, |check, part, _| {
            let term = match part {
                ViewPart::Value(position) => *values.get(position).ok_or(Wrong::malformed())?,
                ViewPart::Type => type_,
            };
            check.infer_written(term, environment)
        })
    }

    /// The type of a move of a view of a finished term.
    #[inline(never)]
    fn infer_viewed(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive: Primitive::Viewed { into, token },
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.viewed(Self::read_node(term, environment), into);
        self.parts_driven(step, |check, part, _| {
            let term = match part {
                ViewedPart::Type => type_,
                ViewedPart::Token => token.term(),
            };
            check.infer_written(term, environment)
        })
    }

    /// The type of the value in a cell read for its tag, of a finished
    /// term.
    #[inline(never)]
    fn infer_tag(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive: Primitive::Tag { token, value },
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.tag(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, _| {
            let term = match part {
                crate::cells::tags::TagPart::Type => type_,
                crate::cells::tags::TagPart::Token => token.term(),
                crate::cells::tags::TagPart::Value => value.term(),
            };
            check.infer_written(term, environment)
        })
    }

    /// The type of a cut of a finished term.
    #[inline(never)]
    fn infer_cut(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (pieces, instance, access) = match self.work().form(term) {
            Form::Primitive {
                type_,
                primitive: Primitive::Cut { access },
            } => (type_, None, access),
            Form::Primitive {
                type_,
                primitive: Primitive::CutThrough { instance, token },
            } => (type_, Some(instance), token),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
        };
        let node = Self::read_node(term, environment);
        match instance {
            None => {
                let step = self.cut::<Alone>(node);
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        CutPart::Pieces => pieces,
                        CutPart::Access => access.term(),
                    };
                    check.infer_written(term, environment)
                })
            }
            Some(instance) => {
                let step = self.cut::<Through>(node);
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        CutThroughPart::Pieces => pieces,
                        CutThroughPart::Instance => instance.term(),
                        CutThroughPart::Access => access.term(),
                    };
                    check.infer_written(term, environment)
                })
            }
        }
    }

    /// The type of a mend of a finished term.
    #[inline(never)]
    fn infer_mend(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (type_, shell, pieces, through) = match self.work().form(term) {
            Form::Primitive {
                type_,
                primitive: Primitive::Mend { shell, pieces },
            } => (type_, shell, pieces, false),
            Form::Primitive {
                type_,
                primitive: Primitive::MendThrough { instance, pieces },
            } => (type_, instance, pieces, true),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
        };
        let pieces: Vec<Term> = pieces.iter().map(Inferable::term).collect();
        let node = Self::read_node(term, environment);
        let piece = |position: usize| pieces.get(position).copied().ok_or(Wrong::malformed());
        match through {
            false => {
                let step = self.mend::<Alone>(node, pieces.len());
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        MendPart::Type => type_,
                        MendPart::Shell => shell.term(),
                        MendPart::Piece(position) => piece(position)?,
                    };
                    check.infer_written(term, environment)
                })
            }
            true => {
                let step = self.mend::<Through>(node, pieces.len());
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        MendThroughPart::Type => type_,
                        MendThroughPart::Instance => shell.term(),
                        MendThroughPart::Piece(position) => piece(position)?,
                    };
                    check.infer_written(term, environment)
                })
            }
        }
    }

    /// The type of a call of a finished term.
    #[inline(never)]
    fn infer_application(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Application {
            function,
            arguments,
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let arguments: Vec<Term> = arguments.iter().collect();
        let subject = self.subject();
        let function = self.infer(function, environment)?;
        let node = Self::read_node(term, environment);
        let step = self.call(node, function, &subject, arguments.len())?;
        self.driven(step, &arguments, environment)
    }

    /// The driver of a finished term of the rule of a call or of a tuple
    /// (`call.rs`): each argument a term written already, checked
    /// against the type of its binder. It gives none last, so the rule
    /// asks none again, and it has no unknown, so no comparison of the
    /// rule waits: the rule is answered what it was given.
    fn driven(
        &mut self,
        mut step: CallStep,
        arguments: &[Term],
        environment: Environment,
    ) -> Rule<Typed> {
        loop {
            step = match step {
                CallStep::Asks(asking) => {
                    let parameter = asking.parameter();
                    let part = self.check_term(
                        arguments[parameter.position],
                        environment,
                        parameter.expected.type_(),
                    )?;
                    asking.answer(self, part)?
                }
                CallStep::AsksAgain(asking) => {
                    let parameter = asking.parameter();
                    let part = self.check_term(
                        arguments[parameter.position],
                        environment,
                        parameter.expected.type_(),
                    )?;
                    asking.answer(self, part)?
                }
                CallStep::OthersWalked(walked) => walked.go_on(self)?,
                CallStep::Waits(waiting) => self.waited(*waiting)?,
                CallStep::Typed(typed) => return Ok(typed),
            }
        }
    }

    /// The rules' answer to a step that waits: it has no unknown, so
    /// what conversion left blocked stays blocked, and the rule refuses
    /// on the unknown it waits on.
    fn waited<S: GoesOn>(&mut self, waiting: Waiting<S>) -> Rule<S::Step> {
        waiting.stays_blocked(self)
    }

    /// The step after one that compared, as the driver of a finished term answers
    /// it (`waited`).
    fn went_on<S: GoesOn>(&mut self, next: Next<S>) -> Rule<S::Step> {
        match next {
            Next::Step(step) => Ok(step),
            Next::Waits(waiting) => self.waited(*waiting),
        }
    }

    /// The driver of a finished term of a rule whose premises are parts
    /// (`parts.rs`): `part` gives the term written already for each
    /// part the rule asks, walked by `part_of`. It has no unknown, so no
    /// comparison of the rule waits: the rule is answered what it was
    /// given.
    fn parts_driven<P: Parts>(
        &mut self,
        mut step: PartStep<P>,
        mut part: impl FnMut(&mut Self, P::Part, Option<Expected>) -> Rule<Typed>,
    ) -> Rule<Typed> {
        loop {
            step = match step {
                PartStep::Asks(asking) => {
                    let given = part(self, asking.part(), asking.expected())?;
                    asking.answer(self, given)?
                }
                PartStep::Waits(waiting) => self.waited(*waiting)?,
                PartStep::Rests(rests) => return Err(rests.refused(self)),
                PartStep::Typed(typed) => return Ok(typed),
            }
        }
    }

    /// A term written already that a rule asks as a part: checked against
    /// the type the rule asks it at, or typed where it asks none.
    fn part_of(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Expected>,
    ) -> Rule<Typed> {
        match expected {
            Some(expected) => self.check_term(term, environment, expected.type_()),
            None => self.infer_written(term, environment),
        }
    }

    /// A case of a finished term at a cursor of its sequence, or a
    /// `match` at the cursor of zero, read with nothing borrowed: its
    /// scrutinee, the body of its motive, the constructors with a branch
    /// of their own, and whether it has a default branch and the proof
    /// of a quotient. O(the branches).
    fn case_read(&self, term: Term, cursor: StatementCursor) -> Result<CaseRead, Wrong> {
        let case = self
            .work()
            .form(term)
            .case_at(cursor.word())
            .ok_or(Wrong::malformed())?;
        let motive = self.work().branch_form(case.motive());
        if motive.names.len() != 1 {
            return Err(Wrong::BinderCount);
        }
        Ok(CaseRead {
            scrutinee: case.scrutinee(),
            motive: motive.body,
            own: case.own().map(|(number, _)| number).collect(),
            default: case.default().is_some(),
            respects: case.respects().is_some(),
        })
    }

    /// The type of a `match` of a finished term.
    #[inline(never)]
    fn infer_case(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        // A `match` stands at the cursor of zero (`Form::case_at`).
        let cursor = StatementCursor::MATCH;
        let case = self.case_read(term, cursor)?;
        let subject = self.subject();
        let scrutinee = self.infer(case.scrutinee, environment)?;
        let mut read = Asked::new(usize::from(case.respects));
        let node = Self::read_node(term, environment);
        let asking = self.eliminate(node, scrutinee, &subject, case.own, case.default)?;
        let motive = Motive::Family(self.infer_written(case.motive, asking.inside())?);
        let step = asking.answer(self, motive)?;
        let mut ends = self.split_driven(step, term, cursor)?;
        let typed = loop {
            ends = match ends {
                MatchEnds::AsksBranchAt(asking) => {
                    // A class of a quotient is its one constructor.
                    let branch =
                        self.branch_of(term, cursor, Arm::Constructor(ConstructorNumber::ONLY))?;
                    let branch = branch.ok_or(Wrong::MissingBranch(ConstructorNumber::ONLY))?;
                    let value = self.branch_at(branch, asking.environment(), &[asking.field()])?;
                    asking.answer(self, value)?
                }
                MatchEnds::AsksRespects(asking) => {
                    // A proof the term lacks is said by the rule of the
                    // part.
                    if case.respects {
                        read.ask(0)?;
                    }
                    let proof = self.stated_respects(term, cursor, asking.inside())?;
                    asking.answer(self, proof)?
                }
                MatchEnds::Typed(typed) => break typed,
            }
        };
        read.whole()?;
        Ok(typed)
    }

    /// The driver of a finished term of the branches of the case at a
    /// cursor of a sequence of one, its rest's aside: each hypothesis the
    /// type the branch states, each branch its body checked against the
    /// type it has. It has no unknown, so no comparison waits.
    fn split_driven<K: SplitKind>(
        &mut self,
        mut step: SplitStep<K>,
        term: Term,
        statement: StatementCursor,
    ) -> Rule<K::Ends> {
        loop {
            step = match step {
                SplitStep::AsksHypothesis(asking) => {
                    let stated = self.stated_hypothesis(term, statement, &asking.hypothesis())?;
                    asking.answer(self, stated)?
                }
                SplitStep::AsksBranch(mut asking) => {
                    let offer = asking.offer(self)?;
                    let branch = self.branch(term, statement, &offer)?;
                    asking.answer(self, branch)?
                }
                SplitStep::Waits(waiting) => self.waited(*waiting)?,
                SplitStep::Ends(ends) => return Ok(ends),
            }
        }
    }

    /// The type of a `cast` of a finished term.
    #[inline(never)]
    fn infer_cast(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Cast {
            from,
            to,
            proof,
            value,
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.cast(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, expected| {
            let term = match part {
                CastPart::From => from,
                CastPart::To => to,
                CastPart::Proof => proof.term(),
                CastPart::Value => value,
            };
            check.part_of(term, environment, expected)
        })
    }

    /// The type of a decided hole of a finished term: its goal is read
    /// where no local is visible, so the term reads nothing of the scope.
    #[inline(never)]
    fn infer_decided(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Decided {
            goal,
            locals,
            certificate,
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.decided(
            Self::read_node(term, environment),
            locals,
            certificate.to_vec(),
        );
        self.parts_driven(step, |check, _, _| {
            check.infer_written(goal, Environment::EMPTY)
        })
    }

    /// The type of an `ap` of a finished term, apart as `infer_cast` is.
    #[inline(never)]
    fn infer_ap(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Ap {
            family,
            left,
            right,
            proof,
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.ap(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, expected| {
            let term = match part {
                ApPart::Family => family.term(),
                ApPart::Left => left,
                ApPart::Right => right,
                ApPart::Proof => proof.term(),
            };
            check.part_of(term, environment, expected)
        })
    }

    /// The branch of an arm of the case at a cursor of a sequence of a
    /// finished term; none where the arm has no branch of its own.
    fn branch_of(
        &self,
        term: Term,
        cursor: StatementCursor,
        arm: Arm,
    ) -> Result<Option<luminus_terms::Branch>, Wrong> {
        let case = self
            .work()
            .form(term)
            .case_at(cursor.word())
            .ok_or(Wrong::malformed())?;
        Ok(match arm {
            Arm::Constructor(number) => match case.taker(number) {
                luminus_terms::Taker::Own(branch) => Some(branch),
                luminus_terms::Taker::Default(_)
                | luminus_terms::Taker::Rest(_)
                | luminus_terms::Taker::Unreached => None,
            },
            Arm::Default => case.default(),
            Arm::Motive | Arm::Respects => None,
        })
    }

    /// A branch a rule offers, of the case at a cursor of a sequence of a
    /// finished term: it binds the fields and the hypotheses offered, and
    /// its body has the type expected.
    fn branch(
        &mut self,
        term: Term,
        cursor: StatementCursor,
        offer: &Offer<'_>,
    ) -> Rule<BranchPart> {
        let branch = self.branch_of(term, cursor, offer.arm)?;
        let form = self
            .work()
            .branch_form(branch.ok_or_else(|| missing(offer.arm))?);
        if form.names.len() != offer.fields.len() + offer.hypotheses.len()
            || form.hypotheses.len() != offer.hypotheses.len()
        {
            return Err(Wrong::FieldCount.into());
        }
        let body = form.body;
        Ok(BranchPart {
            names: Vec::new(),
            body: self.check_term(body, offer.inside, offer.expected.type_())?,
        })
    }

    /// The proof a case of a finished term on a class of a quotient holds
    /// that related values give one value, typed under the three names
    /// the rule gave.
    fn stated_respects(
        &mut self,
        term: Term,
        cursor: StatementCursor,
        inside: Environment,
    ) -> Rule<Typed> {
        let respects = self
            .work()
            .form(term)
            .case_at(cursor.word())
            .and_then(luminus_terms::CaseAt::respects);
        let Some(proof) = respects else {
            return Err(Wrong::Fault(luminus_work::run::FaultKind::QuotientRead).into());
        };
        let form = self.work().branch_form(proof);
        if form.names.len() != 3 || !form.hypotheses.is_empty() {
            return Err(Wrong::BinderCount.into());
        }
        self.infer_written(form.body, inside)
    }

    /// The type a finished term states for a hypothesis a rule asks of:
    /// the branch of the arm states it, or, for the constructor of the
    /// rest of the case, the case.
    fn stated_hypothesis(
        &mut self,
        term: Term,
        cursor: StatementCursor,
        hypothesis: &Hypothesis<'_>,
    ) -> Rule<Option<Value>> {
        let rest = self
            .work()
            .form(term)
            .case_at(cursor.word())
            .and_then(luminus_terms::CaseAt::rest)
            .filter(|rest| hypothesis.arm == Arm::Constructor(rest.constructor))
            .map(|rest| rest.hypotheses);
        let stated = match rest {
            Some(stated) => stated,
            None => {
                let branch = self.branch_of(term, cursor, hypothesis.arm)?;
                self.work()
                    .branch_form(branch.ok_or_else(|| missing(hypothesis.arm))?)
                    .hypotheses
            }
        };
        // A branch that states no hypothesis has none, where the rule
        // allows it: a default branch, or one for a constructor that
        // does not fit.
        if stated.is_empty() {
            return Ok(None);
        }
        if hypothesis.position >= stated.len() {
            return Err(Wrong::FieldCount.into());
        }
        // The stated type is typed, and a type, before the rule compares
        // it with its equation: conversion skips a part of it that is a
        // proof, which no rule would read otherwise.
        let type_ = stated.get(hypothesis.position);
        let typed = self.infer_written(type_, hypothesis.inside)?;
        self.stated_type(typed).map(Some)
    }

    /// A type a finished term states that a rule asks for as a value, as
    /// the hypothesis of a branch, which a driver that writes makes as a
    /// value: walked in the position the rule entered for it and taken
    /// there, a type, and its value.
    fn stated_type(&mut self, typed: Typed) -> Rule<Value> {
        self.take(&typed)?;
        self.is_sort(typed.type_())?;
        Ok(self.value(&typed)?)
    }

    /// The rule of a function type over a finished term. The kind the
    /// term holds is stated: whoever wrote the term found it where the
    /// source wrote none, and a type written back keeps the kind it had
    /// before its parameters were given, which the rule would no longer
    /// find. `builds` says the term is the type of a constructor, with
    /// how many binders of its former it starts with.
    pub(crate) fn infer_function_type(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<Typed> {
        self.infer_function_type_levels(term, environment, builds, None)
            .map(|(typed, _)| typed)
    }

    /// The rule of a function type over a finished term, with the level
    /// of the sort of each binder.
    pub(crate) fn infer_function_type_levels(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
        signature: Option<AwaitedSignature>,
    ) -> Rule<(Typed, Vec<Found>)> {
        let Form::FunctionType {
            kind,
            binders,
            result,
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        // A finished term states its kind; one the writer wrote back may
        // hold a kind not found yet, which the reading waits on.
        let kind = self.kind_value(kind)?;
        let node = Self::read_node(term, environment);
        let step = self.function_type(node, binders.len(), Some(kind), builds, signature)?;
        let asking = self.binders_walked(step, &binders)?;
        let walked = self.infer_written(result, asking.inside())?;
        let (typed, _, levels) = asking.answer(self, walked)?;
        Ok((typed, levels))
    }

    /// The statements of a sequence of a finished term, each by its rule,
    /// in a loop: the sequence they fill, and its result. One level of
    /// nesting whatever their number. `expected` is the type of the
    /// sequence where it is checked against one.
    fn statements(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Expected>,
    ) -> Rule<(InAttempt<Sequence>, Term)> {
        let Form::Sequence { statements, result } = self.work().form(term) else {
            return Err(Wrong::malformed().into());
        };
        let (slots, mut cursor) = (statements.slots() as usize, statements.start());
        let mut sequence = self.sequence(Self::read_node(term, environment), expected, slots);
        loop {
            // The statement is read again from its place, so that nothing
            // of the term is held while a rule runs.
            let read: Option<(Statement, StatementCursor)> = match self.work().form(term) {
                Form::Sequence { statements, .. } => {
                    statements.read(cursor).map(|(statement, next)| {
                        let statement = match statement {
                            SequenceStatement::Bind {
                                type_,
                                mark,
                                constant,
                                value,
                                ..
                            } => Statement::Bind {
                                type_,
                                mark,
                                constant,
                                value,
                            },
                            SequenceStatement::Open { value, names } => Statement::Open {
                                value,
                                count: names.len(),
                            },
                            SequenceStatement::Join {
                                type_, value, ends, ..
                            } => match ends {
                                luminus_terms::Ends::Order(order) => Statement::Join {
                                    type_,
                                    value,
                                    order: Some(order.to_vec()),
                                },
                                luminus_terms::Ends::Unbounded => Statement::Join {
                                    type_,
                                    value,
                                    order: None,
                                },
                                luminus_terms::Ends::Rest(_) => Statement::Label {
                                    type_,
                                    entry: value,
                                },
                            },
                            SequenceStatement::Case(take) => Statement::Case {
                                constructor: take.rest.constructor,
                                count: take.rest.names.len(),
                            },
                        };
                        (statement, next)
                    })
                }
                Form::Variable(_)
                | Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Match(..)
                | Form::Unknown { .. } => None,
            };
            let Some((statement, next)) = read else {
                break;
            };
            self.state_mut().step()?;
            match statement {
                Statement::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    let inside = sequence.inside();
                    let declaring = self.bind_type(Self::read_node(term, inside), mark, constant);
                    let written = self.infer_written(type_, declaring.inside())?;
                    let binding = declaring.answer(self, Some(written))?;
                    let declared = binding.declared().ok_or(Wrong::malformed())?;
                    let inside = sequence.inside();
                    let value = self.check_term(value, inside, declared)?;
                    let valued = binding.answer(self, value)?;
                    let valued = self.went_on(valued)?;
                    valued.bound(self, &mut sequence, None)?;
                }
                Statement::Join {
                    type_,
                    value,
                    order,
                } => {
                    let inside = sequence.inside();
                    let declaring = self.join_begins(Self::read_node(term, inside), None);
                    let written = self.infer_written(type_, declaring.inside())?;
                    let (binding, body) = declaring.answer(self, &mut sequence, written)?;
                    let inside = sequence.inside();
                    let value = self.check_body(value, inside, binding.type_(), body)?;
                    let walked = binding.function(self, value)?;
                    let walked = self.went_on(walked)?;
                    walked.ends(self, &mut sequence, order.as_deref())?;
                }
                Statement::Label { type_, entry } => {
                    let inside = sequence.inside();
                    let node = Self::read_node(term, inside);
                    let declaring = self.label_begins(node, &sequence, None)?;
                    let written = self.infer_written(type_, declaring.inside())?;
                    let typed = declaring.answer(self, written)?;
                    let typed = self.went_on(typed)?;
                    let binding = typed.bound(self, &mut sequence)?;
                    let inside = sequence.inside();
                    let entry = self.check_term(entry, inside, binding.expected().type_())?;
                    let entry = binding.entry(self, entry)?;
                    let entry = self.went_on(entry)?;
                    let names = vec![None; entry.parameters()];
                    entry.ends(self, &mut sequence, &names)?;
                }
                Statement::Open { value, count } => {
                    let inside = sequence.inside();
                    let subject = self.subject();
                    let value = self.infer(value, inside)?;
                    self.open_statement(&mut sequence, value, &subject, &vec![None; count])?;
                }
                Statement::Case { constructor, count } => {
                    let case = self.case_read(term, cursor)?;
                    let inside = sequence.inside();
                    let subject = self.subject();
                    let value = self.infer(case.scrutinee, inside)?;
                    // A statement that failed left its branches open: the
                    // member is refused whole.
                    let asking = self.take_statement(
                        &sequence,
                        value,
                        subject,
                        constructor,
                        case.own,
                        case.default,
                    )?;
                    let motive = Motive::Family(self.infer_written(case.motive, asking.inside())?);
                    let stated = asking.answer(self, motive)?;
                    let step = self.went_on(stated)?;
                    let rest = self.split_driven(step, term, cursor)?;
                    let mut binding = rest.bind(self, &mut sequence, Vec::new())?;
                    let fields = loop {
                        binding = match binding {
                            RestStep::AsksHypothesis(asking) => {
                                let hypothesis = asking.hypothesis();
                                let stated = self.stated_hypothesis(term, cursor, &hypothesis)?;
                                asking.answer(self, &mut sequence, stated)?
                            }
                            RestStep::Bound(bound) => break bound.len(),
                        }
                    };
                    if fields != count {
                        return Err(Wrong::FieldCount.into());
                    }
                }
            }
            cursor = next;
        }
        if sequence.names.given != sequence.names.slots {
            return Err(Wrong::malformed().into());
        }
        Ok((sequence, result))
    }

    /// One binder of a function or of a function type of a finished term,
    /// typed in the environment of the binders before it.
    fn binder(&mut self, binder: Binder, inside: Environment) -> Rule<BinderPart> {
        Ok(BinderPart {
            name: binder.name,
            mark: binder.mark,
            constant: binder.constant,
            type_: self.infer_written(binder.type_, inside)?,
        })
    }

    /// The default of a binder of a finished term, which has the type of
    /// the binder where it is given.
    fn default(
        &mut self,
        binder: Binder,
        inside: Environment,
        asked: Expected,
    ) -> Rule<DefaultPart> {
        Ok(match binder.default {
            Default::Written => DefaultPart::Written,
            Default::Found => DefaultPart::Found,
            Default::Given(default) => {
                DefaultPart::Given(self.check_term(default, inside, asked.type_())?)
            }
        })
    }

    /// Refuses unless a term has a type, in an environment whose values
    /// are variables. The part carries the record of its walk, as
    /// `infer` gives it.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub(crate) fn check_term(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
    ) -> Rule<Typed> {
        Self::part(self, |check| {
            check.walk_checked(term, environment, expected, None)
        })
    }

    /// `check` of the function that is the body `body` awaits: its rule
    /// is given the body (`termination.rs`, `AwaitedBody`).
    ///
    /// # Errors
    ///
    /// As `check`, and `Malformed` where the term is no function.
    pub(crate) fn check_body(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
        body: AwaitedBody,
    ) -> Rule<Typed> {
        if !matches!(self.work().form(term), Form::Function { .. }) {
            return Err(Wrong::malformed().into());
        }
        Self::part(self, |check| {
            check.walk_checked(term, environment, expected, Some(body))
        })
    }

    fn walk_checked(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
        body: Option<AwaitedBody>,
    ) -> Rule<Typed> {
        match self.work().form(term) {
            Form::Function { .. } => {
                return self
                    .nested(|check| check.check_function(term, environment, expected, body));
            }
            Form::Tuple { .. } => {
                return self.nested(|check| check.check_tuple(term, environment, expected));
            }
            Form::Sequence { .. } => {
                return self.nested(|check| check.check_sequence(term, environment, expected));
            }
            // A `match` has its type found.
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Application { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => {}
        }
        let found = self.infer_written(term, environment)?;
        // The part found, at the type expected, by the one rule of a part
        // found where a type is asked, which keeps the part whole. Reading
        // a term written back, a comparison left blocked is handed back
        // to whoever runs the rules, owed, and the part is at its type.
        let checked = match self.checked(found, self.expected(expected))? {
            Next::Waits(waiting) if self.reading_back => waiting.handed_back(self)?,
            next @ (Next::Step(_) | Next::Waits(_)) => self.went_on(next)?,
        };
        // A part of another type says both, as every refusal of a fit.
        checked.map_err(Refusal::from)
    }

    /// A function of a finished term against the type expected of it,
    /// apart from `check` as the forms of `infer_form` are from it.
    #[inline(never)]
    fn check_function(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
        awaited: Option<AwaitedBody>,
    ) -> Rule<Typed> {
        let Form::Function {
            kind,
            binders,
            body,
        } = self.work().form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        // As a function type's (`infer_function_type_levels`).
        let kind = self.kind_value(kind)?;
        let expected = self.expected(expected);
        let node = Self::read_node(term, environment);
        let mut step = self.function(node, expected, (Some(kind), binders.len()), awaited)?;
        loop {
            step = match step {
                FunctionStep::Binder(asking) => {
                    let binder = binders[asking.position()];
                    let part = self.binder(binder, asking.inside())?;
                    let asking = asking.answer_written(self, part)?;
                    let default = self.default(binder, asking.inside(), asking.expected())?;
                    asking.answer(self, default)?
                }
                FunctionStep::Body(asking) => {
                    let walked =
                        self.check_term(body, asking.inside(), asking.expected().type_())?;
                    asking.answer(self, walked)?
                }
                FunctionStep::Waits(waiting) => self.waited(*waiting)?,
                FunctionStep::Typed(typed) => return Ok(typed),
            }
        }
    }

    /// A tuple of a finished term against the type expected of it.
    #[inline(never)]
    fn check_tuple(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
    ) -> Rule<Typed> {
        let Form::Tuple { fields } = self.work().form(term) else {
            return Err(Wrong::malformed().into());
        };
        let fields: Vec<Term> = fields.iter().collect();
        let expected = self.expected(expected);
        let step = self.tuple(Self::read_node(term, environment), expected, fields.len())?;
        self.driven(step, &fields, environment)
    }

    /// A sequence of a finished term against the type expected of it.
    #[inline(never)]
    fn check_sequence(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
    ) -> Rule<Typed> {
        let asked = self.expected(expected);
        let (sequence, result) = self.statements(term, environment, Some(asked))?;
        let inside = sequence.inside();
        let checked = self.check_term(result, inside, expected);
        let result = match checked {
            Ok(result) => result,
            Err(refused) => {
                let mut sequence = sequence.taken(self)?;
                for opened in sequence.opened.drain(..).rev() {
                    match opened {
                        Opened::Taking(taking) => {
                            let _ = self.take_ends(taking);
                        }
                        Opened::Refined(before) => self.refine_to(before),
                        // The member is refused whole: the label's body
                        // ends as it is.
                        Opened::Label(frame) => {
                            let _ = self.label_frame_ends(frame);
                        }
                    }
                }
                return Err(refused);
            }
        };
        let ended = self.sequence_ends(Self::read_node(term, environment), sequence, result)?;
        self.went_on(ended)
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
        let frame = self.state_mut().values().frame(environment, 1);
        self.state_mut().values().give_in_frame(frame, 0, value);
        self.evaluate(term, Environment::of(environment, frame, 1))
    }
}

/// The statements of a sequence being written, each with the binders of
/// the names it binds, and how many names those are: a sequence with no
/// end yet, which `SequenceEnds::ended` writes with its result, in one
/// call of the builder. Only the rules of a statement add to it.
#[derive(Default, Debug)]
pub struct Statements {
    pub(crate) statements: Vec<Bound>,
    pub(crate) bound: u32,
}

/// What a finished term that lacks the branch of an arm a rule offers
/// refuses: the constructor with no branch.
fn missing(arm: Arm) -> Wrong {
    match arm {
        Arm::Constructor(number) => Wrong::MissingBranch(number),
        Arm::Default | Arm::Motive | Arm::Respects => Wrong::malformed(),
    }
}

impl<'s> Typing<'s> {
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
        self.alive(mark.attempt())?;
        let (new, undecided) = sequence.opened_at;
        let (marked_new, marked_undecided) = mark.counts();
        if marked_new < new || marked_undecided < undecided {
            return Err(Wrong::Misplaced);
        }
        let verdict = self.verdict_since(mark);
        let members = self.undecided_since(mark).to_vec();
        sequence.hold(self, verdict, &members);
        self.bound_since(mark);
        Ok(())
    }
}
