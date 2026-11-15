//! Typing: the rules, and the type of a finished term.
//!
//! A rule is a method that owns the order of its steps and its checks, and
//! takes each part it types from whoever drives it, as a function: the
//! type of an argument, of a binder, of a branch. So a rule is written
//! once and has two drivers. The kernel's, `infer` and `check` below,
//! walks a finished term. An elaborator's walks the source, and writes the
//! term as each part is typed. The rules are `is_sort`, `call`,
//! `function` and `function_type`, `eliminate` and `take_statement` in
//! `matching.rs`, and the rules of a declaration in `admit.rs`; and, for
//! sequences, tuples and records, `sequence` with `bind_statement` and
//! `open_statement`, `tuple_type`, `tuple` and `projection`. Whether a call is a term, and what a
//! definition runs, are the rules of `action.rs`, which `call`,
//! `mention_type` and `function` ask.
//!
//! A sort holds the level it stands at (`level.rs`): the type of a sort
//! is a sort one level up, a function type and a tuple type stand at the
//! `max` of the levels of their parts, and a type found fits the type
//! expected at levels as low or lower (`fits`, `has_type`).
//!
//! A sequence is typed in a loop over one frame, as it is evaluated
//! (`evaluate.rs`): the two rules of a statement give each name a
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
//! none: it hands the driver each binder as a `Parameter`, with the type
//! under the arguments before it and the default the binder writes, as a
//! value there, so that a driver which reads a source that leaves the
//! binder out has what to answer. A default is a part of the function
//! type: the rules of a function type and of a tuple type ask their
//! driver for it and check it against its binder, in both runs. A type
//! that has one value is built by `one_value`, for a binder or a hole of
//! such a type.
//!
//! A rule also says where each part it asks for stands, for the count of
//! uses (`count.rs`): erased, given to a binder of a type and a mark, the
//! result of a function. It says so before it asks its driver for the
//! part, and a driver says only where the part is in the source
//! (`Check::at`) and, for a part it walks before the rule that takes it,
//! that it is a subject (`Check::subject`). So a driver holds nothing of
//! the classes or of the count. The kind of a function type that states
//! none, and whether a type belongs to a marked sort, are found by the
//! rules of `class.rs`.
//!
//! Time: for the kernel's driver, one visit for each term and environment
//! in an erased position, through the memo of types, a closed term
//! counting once whatever its environment (Rocq keys its typing cache the
//! same way, `kernel/hConstr.ml`), and one visit for each place a term
//! stands in a counted position, since its uses are counted there; plus
//! the conversions the rules ask. Space: one entry for each visit. A rule
//! itself is O(1) for each part it is given, beside the class of the type
//! of a binder.

use luminus_terms::{
    Binder, Bound, Class, Declaration, Default, Form, Kind, Kinded, Known, Name, Read,
    SequenceStatement, Site, StatementCursor, Target, Term, Variable,
};

use crate::rules::action::Verdict;
use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Computes, Entry, Given, Obligation, Raised, Subject, SubjectKind};
use crate::rules::evaluate::Arm;
use crate::rules::level::Found;
use crate::rules::matching::{
    BranchPart, Hypothesis, Motive, Offer, Respects, RespectsPart, Taking,
};
use crate::rules::run::{Conversion, Differ, Part, Refusal, Run, Wrong};
use crate::rules::shape::DefaultShape;
use crate::rules::typed::{Expected, Over, Typed, Writing};
use crate::rules::value::{Arguments, Closure, Environment, Frame, Global, RigidNode, Value};

/// What a type is to a number written at it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Numeric {
    /// The `Natural`.
    Natural,
    /// The `Integer`, whose values are written with its constructors.
    Integer,
    /// An integer type: whether it is signed and how many bits it has,
    /// each where it is closed.
    Fixed {
        signed: Option<bool>,
        bits: Option<u32>,
    },
    /// The `Part`.
    Part,
    /// The `Rational`.
    Rational,
    /// A float type, `Float(precision)`: whether it is of double
    /// precision, where the precision is closed.
    Float {
        double: Option<bool>,
    },
    Other,
}

/// How the term of the type of a literal is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Written {
    Mention,
    Applied,
    Other,
}

/// The binders of a function type, or of a function, some given.
#[derive(Clone, Copy, Debug)]
pub struct Telescope {
    closure: Closure,
    outside: Environment,
    /// The kind, where it is found; none where it waits, or is the
    /// least so far, and is then asked where a rule reads it
    /// (`Check::telescope_kind`).
    kind: Option<Kind>,
    frame: Frame,
    given: u32,
    count: u32,
    /// Where the telescope shows the row of an `Equal`: what the row
    /// adds to the binders (`equality.rs`).
    row: Option<u32>,
}

impl Telescope {
    /// How many binders there are.
    #[must_use]
    pub fn count(&self) -> u32 {
        self.count
    }

    /// How many binders have a value.
    #[must_use]
    pub fn given(&self) -> u32 {
        self.given
    }

    /// The kind of the function or of the function type, where it is
    /// found.
    #[must_use]
    pub fn kind(&self) -> Option<Kind> {
        self.kind
    }

    pub(crate) fn closure(&self) -> Closure {
        self.closure
    }
}

/// The names of a sequence, some bound: one frame that its statements
/// fill in order.
#[derive(Clone, Copy, Debug)]
pub struct Names {
    pub(crate) outside: Environment,
    frame: Frame,
    pub(crate) start: u32,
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
/// it where one is known, whether it owes that type to be a proposition,
/// the statements written, and the statements that took a value apart,
/// which end with it. Only the rules make one and add to it.
#[derive(Debug)]
pub struct Sequence<U> {
    /// The environment it stands in.
    outside: Environment,
    pub(crate) names: Names,
    expected: Option<Expected<U>>,
    owes: bool,
    /// Whether its rules write its statements: its node is to write.
    pub(crate) writes: bool,
    /// How many binders were open in the writer where it was opened.
    depth: u32,
    pub(crate) written: Statements,
    /// What its statements left open to its end, in the order they
    /// opened it: what a statement that took a value apart learned, and
    /// the rest of the sequence a label made its body.
    pub(crate) opened: Vec<Opened<U>>,
}

/// What a statement of a sequence leaves open to the end of the sequence.
#[derive(Debug)]
pub(crate) enum Opened<U> {
    Taking(Taking<U>),
    Label(crate::rules::join::LabelFrame),
    /// A variable a statement opened, defined as the constructor of its
    /// names to the end of the sequence: the refinement before it.
    Refined(Option<crate::rules::value::Refinement<U>>),
}

impl<U: Copy> Sequence<U> {
    /// The environment of the names bound so far.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.names.inside()
    }

    /// The type expected of it, where one is known.
    #[must_use]
    pub fn expected(&self) -> Option<Expected<U>> {
        self.expected
    }

    /// Whether its rules write its statements.
    #[must_use]
    pub(crate) fn writes(&self) -> bool {
        self.writes
    }

    /// Whether a statement of it took a value apart: what it learned
    /// holds to its end.
    #[must_use]
    pub fn took(&self) -> bool {
        self.opened
            .iter()
            .any(|opened| matches!(opened, Opened::Taking(_)))
    }

    pub(crate) fn names_mut(&mut self) -> &mut Names {
        &mut self.names
    }

    pub(crate) fn set_expected(&mut self, expected: Expected<U>) {
        self.expected = Some(expected);
    }

    /// Where its next statement stands: the binders open before it are
    /// those open where the sequence was opened and its names so far.
    pub(crate) fn next_at(&self) -> StatementAt {
        StatementAt(self.depth + self.written.names.len() as u32)
    }

    /// A statement a rule wrote, in the order of the sequence. The one
    /// place a statement is written: its terms are taken where it stands
    /// (`Check::statement_part`).
    pub(crate) fn push_written(&mut self, statement: luminus_terms::Bound) {
        if self.writes {
            self.written.statements.push(statement);
        }
    }
}

/// Where a statement of a sequence a rule writes stands: how many
/// binders are open in the writer before it, which the sequence derives
/// (`Sequence::next_at`) and no rule reads off where the writer stands.
#[derive(Clone, Copy, Debug)]
pub(crate) struct StatementAt(u32);

/// A statement that binds one name, between its type and its value
/// (`Check::bind_type`, `Check::bind_value`).
#[derive(Debug)]
#[must_use]
pub struct Binding<U> {
    mark: Option<Class>,
    /// Whether the statement binds a constant: its value is one the
    /// checker computes.
    constant: bool,
    /// Where the position of the value was entered.
    entry: crate::rules::count::Entry,
    declared: Option<Value<U>>,
    /// The type the statement writes, typed.
    written: Option<Typed<U>>,
    raised: Raised,
    /// Where the statement writes no type: the value as a subject, and
    /// whether its position is counted.
    untyped: Option<(Subject, bool)>,
}

impl<U: Copy> Binding<U> {
    /// The type the statement declares, which its value is checked
    /// against.
    #[must_use]
    pub fn declared(&self) -> Option<Value<U>> {
        self.declared
    }

    /// The type the statement declares, as the type its value is asked
    /// at.
    #[must_use]
    pub fn expected(&self) -> Option<Expected<U>> {
        self.declared.map(Expected::of)
    }
}

/// The fields of a record type, for whoever reads their names.
#[derive(Clone, Copy, Debug)]
pub struct Fields {
    pub count: usize,
    /// The binders of the tuple type, or of the constructor with the
    /// parameters of the type given, which come before its fields; none
    /// for a constructor with no binder.
    pub telescope: Option<Telescope>,
    /// Whether the type is a tuple type, and not a `type` of one
    /// constructor.
    pub of_tuple: bool,
}

/// What a call that builds a value builds it with: a constructor, whose
/// arguments after the parameters of its type are its fields, or a
/// former; a tuple is built as a constructor of no parameter.
#[derive(Clone, Copy)]
pub(crate) enum Builds {
    Constructor { parameters: u32 },
    Former,
}

/// The fields of a record type: a tuple type, or a `type` of one
/// constructor at its parameters.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Record {
    /// The binders of the constructor or of the tuple type, the
    /// parameters given; none for a constructor with no binder.
    pub(crate) telescope: Option<Telescope>,
    pub(crate) parameters: u32,
    /// The constructor, read where the former it was found from is
    /// (`State::constructor_mentions`), at its parameters; none for a
    /// tuple type.
    pub(crate) constructor: Option<RigidNode>,
}

impl Record {
    pub(crate) fn fields(&self) -> u32 {
        self.telescope
            .map_or(0, |telescope| telescope.count - self.parameters)
    }
}

/// A binder of a call, of a constructor or of a tuple, as its rule hands
/// it to the driver that answers its argument.
#[derive(Clone, Copy, Debug)]
pub struct Parameter<U> {
    /// Its number among the binders the rule asks for.
    pub position: usize,
    /// Its type, under the arguments before it: the type the rule asks
    /// the argument at.
    pub expected: Expected<U>,
    pub mark: Option<Class>,
    /// Whether the callee is erased, so that every binder is held
    /// `ghost`.
    pub erased: bool,
    /// What a call that leaves it out gets, a given default as its value
    /// under the arguments before it. A driver that is shown every
    /// argument does not read it.
    pub default: DefaultShape<U>,
    /// Whether the rule asks it again, once every other argument is
    /// walked, where the driver answered `Argument::Last` the first time.
    pub last: bool,
    /// Whether the rule asks, before the binders given last are asked
    /// again, where the other arguments ended and in no position of a
    /// binder: a driver writes there what must stand before them, and
    /// answers `Argument::Last`. Asked once, of the first given last.
    pub before: bool,
}

/// What a driver answers for a binder of a call, a constructor or a
/// tuple: its part, or that it gives it last. The rule gives the binders
/// after one given last a variable that stands for it
/// (`Check::stands_for_last`), and asks the part again once the others
/// are walked, in a position of its binder, at its type under the values
/// given then; each later binder's type is asked again under them, and
/// what was given there must have it. So what a later argument gives
/// back, bound in front of the statement, is in scope of a token left
/// out and of the binders its request leaves open (`language/tokens.md`,
/// Where the search runs). A driver gives last no binder a later one
/// that it gives reads (`Check::binders_read`).
pub enum Argument<U> {
    Given(Typed<U>),
    Last,
}

impl<U> From<Typed<U>> for Argument<U> {
    fn from(typed: Typed<U>) -> Self {
        Self::Given(typed)
    }
}

/// A binder of a call handed to its driver, where its argument stands,
/// and, for a key, where its constant standing was entered.
type Begun<U> = (Parameter<U>, Raised, Option<Entry>);

/// The mark and the type of a binder that writes a default, and whether
/// it gives one.
type Defaulted<U> = (usize, Option<Class>, Value<U>, bool);

/// A function type typed, its kind, and the level of the sort of each of
/// its binders.
type FunctionTyped<U> = (Typed<U>, Kinded<U>, Vec<Found>);

/// What a driver answers for a binder of a function type or of a tuple
/// type: its name, its mark, and its type typed.
#[derive(Debug)]
pub struct BinderPart<U> {
    pub name: Option<Name>,
    pub mark: Option<Class>,
    /// Whether its type is written `constant T`: a key.
    pub constant: bool,
    pub type_: Typed<U>,
}

/// What a binder writes for a call that leaves it out: nothing, `= _`,
/// or a default typed, which has the type of the binder.
#[derive(Debug)]
pub enum DefaultPart<U> {
    Written,
    Found,
    Given(Typed<U>),
}

/// What a driver answers for a binder of a function: the binder it
/// writes, or none, and the rule states the type it is asked at.
#[derive(Debug)]
pub enum Binds<U> {
    Written {
        part: BinderPart<U>,
        default: DefaultPart<U>,
    },
    Stated {
        name: Option<Name>,
    },
}

/// The binders written, each with the variable the writer opened for it,
/// for the node of a writer: a run that reads opens none.
fn written_binders(written: &[(Option<Variable>, Binder)]) -> Vec<(Variable, Binder)> {
    written
        .iter()
        .filter_map(|(variable, binder)| variable.map(|variable| (variable, *binder)))
        .collect()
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
        value: Term,
        count: usize,
    },
    Take {
        value: Term,
        type_: Term,
        constructor: u32,
        count: usize,
        own: Vec<u32>,
        default: bool,
    },
    Join {
        type_: Term,
        value: Term,
        order: Option<Vec<u32>>,
    },
    /// A join point whose body is the rest of the sequence: its value is
    /// the entry.
    Label {
        type_: Term,
        entry: Term,
    },
}

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A refusal of a rule, as the error of whoever drives it.
pub(crate) fn refusal<U, E: From<Refusal<U>>>(wrong: Wrong) -> E {
    Refusal::Wrong(wrong).into()
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The value with definitions opened until its head is none, and a
    /// call that is then stuck read by a rule of computation.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn weak_head(&mut self, value: Value<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        let mut from = value;
        loop {
            let mut value = self.state.weak_head(&self.run, from)?;
            // A call opened on the way that a rule reads
            // (`computation.rs`).
            if self.run.any_rules()
                && self.is_stuck(value)
                && let Some(read) = self.nested(|check| check.read_on_the_way(from, value))?
            {
                from = read;
                continue;
            }
            // A cast at the head, a `match` on a proof and a call of a
            // declared function whose result names its value are opened
            // by rules that compare (`Check::compared_step`).
            let neutral = match value {
                Value::Neutral(neutral) => neutral,
                // A call of a declared function used whole is a rigid
                // value, opened by the same rule.
                Value::Rigid(rigid) => match self.nested(|check| check.declared_value(rigid))? {
                    Some(computed) => {
                        from = computed;
                        continue;
                    }
                    None => return Ok(value),
                },
                _ => return Ok(value),
            };
            // A neutral found to open by nothing is told so again while
            // no variable was defined and no unknown solved
            // (`Region::stuck`).
            let now = self.state.settled(&self.run);
            if self.state.shortcuts.stuck
                && self.state.region.stuck.get(neutral) == Some(now << 1 | 1)
            {
                return Ok(value);
            }
            let stepped = self.compared_step(neutral)?;
            match stepped {
                Some(stepped) => from = stepped,
                None => {
                    if !self.run.any_rules() && self.state.settled(&self.run) == now {
                        self.waits_whole(neutral, now);
                    }
                    value = Value::Neutral(neutral);
                    return Ok(value);
                }
            }
        }
    }

    /// The unknown a value waits on, where its head, with definitions
    /// opened, is one: what a driver asks before a rule that reads the
    /// head of a type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn waits_on(&mut self, value: Value<R::Unknown>) -> Result<Option<R::Unknown>, Wrong> {
        let waited_before = self.rule_waits.take();
        let weak = self.weak_head(value)?;
        // A rule that would read the head once an unknown is solved.
        let waited = std::mem::replace(&mut self.rule_waits, waited_before);
        Ok(self.state.flexible(weak).or(waited))
    }

    /// Why a value is not what a rule asks: it waits on the unknown at its
    /// head, or it is wrong.
    pub(crate) fn refuse(&self, value: Value<R::Unknown>, wrong: Wrong) -> Refusal<R::Unknown> {
        match self.state.flexible(value) {
            Some(unknown) => Refusal::Stuck(unknown),
            None => Refusal::Wrong(wrong),
        }
    }

    /// The telescope of a function type, with no binder given.
    ///
    /// # Errors
    ///
    /// `NotAFunction` where the type is no function type, and where it
    /// waits on an unknown, that unknown.
    pub fn telescope(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Telescope, R> {
        self.telescope_or(type_, Wrong::NotAFunction)
    }

    fn telescope_or(&mut self, type_: Value<R::Unknown>, wrong: Wrong) -> Rule<'s, Telescope, R> {
        match self.weak_head(type_)? {
            Value::FunctionType(closure) => Ok(self.telescope_of(closure)?),
            Value::Over(over) => Ok(self.over_telescope(over)?),
            other => match self.row_of_type(other)? {
                // A proof of an equality of two functions is called.
                Some(crate::rules::equality::Row::Pointwise(telescope)) => Ok(telescope),
                Some(crate::rules::equality::Row::Type(type_)) => {
                    self.nested(|check| check.telescope_or(type_, wrong))
                }
                _ => Err(self.refuse(other, wrong)),
            },
        }
    }

    /// The fields of a type, where it is a record: a tuple type, or a
    /// `type` of one constructor applied to its parameters.
    pub(crate) fn record(&mut self, type_: Value<R::Unknown>) -> Result<Option<Record>, Wrong> {
        let former = match self.weak_head(type_)? {
            Value::TupleType(closure) => {
                return Ok(Some(Record {
                    telescope: Some(self.telescope_of(closure)?),
                    parameters: 0,
                    constructor: None,
                }));
            }
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0],
            _ => return Ok(None),
        };
        // A class of a quotient is no record: only a `match` reads its
        // value.
        if self.is_known(former.global(), |known| {
            matches!(known, luminus_terms::Known::Quotient { .. })
        }) {
            return Ok(None);
        }
        // A proof of an equality is read by the fields of what the
        // equality stands for.
        if let Some(equality) = self.equality_of(former) {
            return match self.row(equality)? {
                Some(crate::rules::equality::Row::Fields(telescope, parameters)) => {
                    Ok(Some(Record {
                        telescope: Some(telescope),
                        parameters,
                        constructor: None,
                    }))
                }
                Some(crate::rules::equality::Row::Type(type_)) => {
                    self.nested(|check| check.record(type_))
                }
                _ => Ok(None),
            };
        }
        let Some(Declaration::Former { parameters, .. }) =
            self.state
                .declaration(&self.run, former.global(), Part::Kind)
        else {
            return Ok(None);
        };
        // A `type` with an index has no eta: which constructor a value
        // is of says what its indices are.
        if former.arguments.map_or(0, |given| given.count) != parameters {
            return Ok(None);
        }
        let [mention] = self.state.constructor_mentions(&self.run, former.mention)[..] else {
            return Ok(None);
        };
        let constructor = RigidNode {
            mention,
            arguments: former.arguments,
        };
        let (telescope, _) = self.fields_of(former, mention)?;
        Ok(Some(Record {
            telescope,
            parameters,
            constructor: Some(constructor),
        }))
    }

    /// The fields of a type that must be a record.
    pub(crate) fn record_or_refuse(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Record, R> {
        match self.record(type_)? {
            Some(record) => Ok(record),
            None => {
                let weak = self.weak_head(type_)?;
                Err(self.refuse(weak, Wrong::NotARecord))
            }
        }
    }

    pub(crate) fn telescope_of(&mut self, closure: Closure) -> Result<Telescope, Wrong> {
        let node = self.state.region.closures[closure.0];
        let (kind, count, _) = self.state.shape(&self.run, node)?;
        Ok(Telescope {
            closure,
            outside: node.environment,
            kind: match kind {
                Kinded::Is(kind) => Some(kind),
                Kinded::Waits(_) => None,
            },
            frame: self.state.region.frame(node.environment, count),
            given: 0,
            count: count as u32,
            row: None,
        })
    }

    /// A telescope that shows a row of an `Equal` over its binders.
    pub(crate) fn telescope_with_row(
        &mut self,
        mut telescope: Telescope,
        row: crate::rules::value::RowNode<R::Unknown>,
    ) -> Telescope {
        if matches!(row, crate::rules::value::RowNode::Pointwise { .. }) {
            // A proof of an equality of two functions is erased.
            telescope.kind = Some(Kind::Erased);
        }
        telescope.row = Some(self.state.region.rows.push(row).index() as u32);
        telescope
    }

    /// The binders of one of the two types a row type is over, anew: those
    /// of a function type or of a tuple type, or the fields of a
    /// constructor of a `type` applied, its parameters given. The answer
    /// holds how many are given.
    fn side_telescope(
        &mut self,
        type_: Value<R::Unknown>,
        constructor: Option<u32>,
    ) -> Result<(Telescope, u32), Wrong> {
        match (self.weak_head(type_)?, constructor) {
            (Value::FunctionType(closure) | Value::TupleType(closure), None) => {
                Ok((self.telescope_of(closure)?, 0))
            }
            (Value::Rigid(rigid), Some(number)) => {
                let node = self.state.region.rigids[rigid.0];
                let constructor = self
                    .state
                    .constructor_mention(&self.run, node.mention, number as usize)
                    .ok_or(Wrong::Malformed)?;
                let telescope = self.fields_of(node, constructor)?.0;
                let telescope = telescope.ok_or(Wrong::Malformed)?;
                Ok((telescope, telescope.given))
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// The binders a row type is over: the first of its first type. A
    /// proof of it is erased.
    pub(crate) fn over_telescope(
        &mut self,
        over: crate::rules::value::Over<R::Unknown>,
    ) -> Result<Telescope, Wrong> {
        let crate::rules::value::RowNode::Over {
            left,
            constructor,
            upto,
            ..
        } = self.state.region.rows[over.0]
        else {
            return Err(Wrong::Malformed);
        };
        let (mut telescope, given) = self.side_telescope(left, constructor)?;
        telescope.count = given + upto;
        telescope.kind = Some(Kind::Erased);
        telescope.row = Some(over.0.index() as u32);
        Ok(telescope)
    }

    /// What a row type gives once its binders have values: the `Equal`
    /// of the type of the next binder of its first type and of that of
    /// its second, whose binders before are given the values cast, or of
    /// the two results past the last binder. O(the binders).
    fn over_result(
        &mut self,
        telescope: &Telescope,
        node: crate::rules::value::RowNode<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let crate::rules::value::RowNode::Over {
            former,
            sort,
            left,
            right,
            constructor,
            ..
        } = node
        else {
            return Err(Wrong::Malformed);
        };
        let (mut one, given) = self.side_telescope(left, constructor)?;
        let (mut other, _) = self.side_telescope(right, constructor)?;
        let values = self.given(telescope);
        for position in given..values.count {
            let value = self.state.region.value(values.start + position);
            let value = value.ok_or(Wrong::Malformed)?;
            let (before, after) = (self.parameter(&one)?, self.parameter(&other)?);
            let seen = self.cast_value(before, after, value);
            self.give(&mut one, value)?;
            self.give(&mut other, seen)?;
        }
        let (of_one, of_other) = if one.given < one.count {
            (self.parameter(&one)?, self.parameter(&other)?)
        } else {
            (
                self.nested(|check| check.result(&one))?,
                self.nested(|check| check.result(&other))?,
            )
        };
        Ok(self.equal_at(former, sort, of_one, of_other))
    }

    fn row_of(&self, telescope: &Telescope) -> Option<crate::rules::value::RowNode<R::Unknown>> {
        let row = luminus_structures::Id::from_index(telescope.row? as usize);
        Some(self.state.region.rows[row])
    }

    pub(crate) fn next_binder(&self, telescope: &Telescope) -> Result<Binder, Wrong> {
        let node = self.state.region.closures[telescope.closure.0];
        self.state
            .binder(&self.run, node, telescope.given as usize)
            .map_err(|_| Wrong::ArgumentCount)
    }

    /// The values given to the binders of a telescope so far.
    pub(crate) fn given(&self, telescope: &Telescope) -> Arguments {
        Arguments {
            start: self.state.region.frames[telescope.frame.0].start,
            count: telescope.given,
        }
    }

    pub(crate) fn inside(telescope: &Telescope) -> Environment {
        Environment::of(telescope.outside, telescope.frame, telescope.given)
    }

    /// The type of the next binder, under the values given so far, as
    /// the type its argument is asked at.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn parameter_expected(
        &mut self,
        telescope: &Telescope,
    ) -> Result<Expected<R::Unknown>, Wrong> {
        Ok(Expected::of(self.parameter(telescope)?))
    }

    /// The type of the next binder, under the values given so far.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn parameter(&mut self, telescope: &Telescope) -> Result<Value<R::Unknown>, Wrong> {
        if let Some(crate::rules::value::RowNode::Fields { types, parameters }) =
            self.row_of(telescope)
        {
            let field = telescope
                .given
                .checked_sub(parameters)
                .filter(|field| *field < types.count)
                .ok_or(Wrong::ArgumentCount)?;
            return self
                .state
                .region
                .value(types.start + field)
                .ok_or(Wrong::Malformed);
        }
        let binder = self.next_binder(telescope)?;
        let instance = self.state.region.closures[telescope.closure.0].instance;
        self.state
            .evaluate(&self.run, instance, binder.type_, Self::inside(telescope))
    }

    /// Gives the next binder its value.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn give(
        &mut self,
        telescope: &mut Telescope,
        value: Value<R::Unknown>,
    ) -> Result<(), Wrong> {
        if telescope.given == telescope.count {
            return Err(Wrong::ArgumentCount);
        }
        let start = self.state.region.frames[telescope.frame.0].start;
        self.state.region.give(start + telescope.given, value);
        telescope.given += 1;
        Ok(())
    }

    /// Gives the next binder a new variable of its type.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn bind(&mut self, telescope: &mut Telescope) -> Result<Value<R::Unknown>, Wrong> {
        let type_ = self.parameter(telescope)?;
        let local = self.state.region.local(type_);
        self.give(telescope, local)?;
        Ok(local)
    }

    /// The result type, or the body of a function, once every binder has a
    /// value.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where a binder has none.
    pub fn result(&mut self, telescope: &Telescope) -> Result<Value<R::Unknown>, Wrong> {
        if telescope.given != telescope.count {
            return Err(Wrong::ArgumentCount);
        }
        if let Some(row @ crate::rules::value::RowNode::Over { .. }) = self.row_of(telescope) {
            return self.over_result(telescope, row);
        }
        let node = self.state.region.closures[telescope.closure.0];
        let (_, _, Some(result)) = self.state.shape(&self.run, node)? else {
            return Err(Wrong::Malformed);
        };
        let result =
            self.state
                .evaluate(&self.run, node.instance, result, Self::inside(telescope))?;
        match self.row_of(telescope) {
            Some(crate::rules::value::RowNode::Pointwise {
                former,
                left,
                right,
            }) => {
                let given = self.given(telescope);
                let left = self.state.applied(&self.run, left, given)?;
                let right = self.state.applied(&self.run, right, given)?;
                Ok(self.equal_at(former, result, left, right))
            }
            _ => Ok(result),
        }
    }

    /// `fits` in a rule that states a type and asks that what is expected
    /// fits it: where the comparison meets an unknown, it is kept to be
    /// asked again, as `checked` keeps one, so no run that can wait
    /// refuses there (`Run::comparison_stuck`).
    ///
    /// # Errors
    ///
    /// As `fits`, but where it meets an unknown.
    pub fn fits_kept(
        &mut self,
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        match self.fits(found, expected) {
            Err(Refusal::Stuck(on)) => R::comparison_stuck(self, found, expected, on),
            answer => answer,
        }
    }

    /// Refuses unless a type found fits the type expected: it is that
    /// type at levels as low or lower, a function type by its result
    /// (`language/theory.md`, Universes).
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level` where the levels refuse, and the unknown the
    /// comparison waits on.
    pub fn fits(
        &mut self,
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        self.level_refused = false;
        let compared = self.convert_fit(found, expected);
        let differ = matches!(compared, Ok(Conversion::Different)) && !self.level_refused;
        R::fitted(self, differ.then_some(Differ { found, expected }));
        match compared? {
            Conversion::Equal => Ok(()),
            // A comparison that a fact about levels refused is refused
            // over the levels.
            Conversion::Different if self.level_refused => Err(Wrong::Level.into()),
            Conversion::Different => Err(Wrong::Mismatch.into()),
            Conversion::Stuck(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// Refuses unless a value of a type found stands where a type is
    /// expected. Where a marked sort is expected of a type, the type
    /// belongs to it by its class, which is no conversion
    /// (`language/theory.md`, rule 2 of Rules): `value` answers the type.
    /// Any other pair is compared by `fits`.
    ///
    /// # Errors
    ///
    /// `Mismatch`, the unknown the comparison waits on, and what `value`
    /// refuses.
    pub fn has_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
        value: impl FnOnce(&mut Self) -> Result<Value<R::Unknown>, E>,
    ) -> Result<(), E> {
        let sorts = (
            self.weak_head(found).map_err(refusal)?,
            self.weak_head(expected).map_err(refusal)?,
        );
        let (Value::Sort(_, found_level), Value::Sort(sort, expected_level)) = sorts else {
            return Ok(self.fits(found, expected)?);
        };
        if !self
            .levels_at_most(found_level, 0, expected_level)
            .map_err(refusal)?
        {
            return Err(refusal(Wrong::Level));
        }
        match sort {
            None => Ok(()),
            Some(sort) => {
                let type_ = value(self)?;
                self.oblige(Obligation::Belongs { type_, sort })
                    .map_err(refusal)
            }
        }
    }

    /// The rule of a type: the type of what stands as a type is a sort.
    /// The answer is the level the sort stands at.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown the type waits on.
    pub fn is_sort(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Found, R> {
        match self.weak_head(type_)? {
            Value::Sort(_, level) => Ok(level),
            other => Err(self.refuse(other, Wrong::NotAType)),
        }
    }

    /// The rule of a sort: a type of the class it states, one level
    /// above its own (`level.rs`). A sort written has a site of its own,
    /// but one at the lowest level (`lowest`), which names no level.
    ///
    /// # Errors
    ///
    /// `Malformed` where the node read is no sort.
    pub fn sort(
        &mut self,
        node: Over<'s, R>,
        class: Option<Class>,
        lowest: bool,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let site = match <R::Writing as Writing>::existing(node) {
            Some((term, _)) => match self.run.root().form(term) {
                Form::Sort(_, site) => site,
                _ => return Err(Wrong::Malformed.into()),
            },
            None if lowest => None,
            None => Some(self.new_site()?),
        };
        let type_ = self.type_of_sort(site)?;
        Ok(self.typed(node, type_, None, |builder| builder.sort(class, site)))
    }

    /// The rule of a mention of a member: of the type it is declared at,
    /// read at a site of its own where its block has levels, and none
    /// where it is of the block in work or of a block with none.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub fn mention(&mut self, node: Over<'s, R>, target: Target) -> Rule<'s, Typed<R::Unknown>, R> {
        let site = match <R::Writing as Writing>::existing(node) {
            Some((term, _)) => match self.run.root().form(term) {
                Form::Mention(_, site) => site,
                _ => return Err(Wrong::Malformed.into()),
            },
            None => match target {
                Target::Own(_) => None,
                Target::Imported(import) => {
                    let (block, _) = self.run.imported(import);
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
        let root = self.state.root;
        let global = self.state.resolve(&self.run, root, target);
        let function = matches!(self.weak_head(type_)?, Value::FunctionType(_));
        let holding = self.mention_holds(target, global, function);
        let typed = self.typed(node, type_, holding, |builder| {
            builder.mention(target, site)
        });
        Ok(typed)
    }

    /// The type of a mention of a member at a site of the block in work.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub fn mention_type(
        &mut self,
        target: Target,
        site: Option<Site>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let root = self.state.root;
        let mention = self.state.mention_of(&self.run, root, target, site)?;
        let global = mention.global();
        let type_ = self.state.declared_type(&self.run, mention)?;
        if self.count.erased == 0
            && let Value::FunctionType(closure) = self.weak_head(type_)?
        {
            let node = self.state.region.closures[closure.0];
            // A declared type is closed before it is mentioned, so its
            // kind waits on no unknown.
            match self.kind_read(node) {
                Ok(Kind::Erased) => self.erased_mention(),
                Ok(_) | Err(Refusal::Stuck(_)) => {}
                Err(Refusal::Wrong(wrong)) => return Err(wrong),
            }
        }
        // A declared value whose name holds it erased is mentioned where
        // nothing runs.
        if self.count.erased == 0
            && let Some(Declaration::External {
                mark: Some(mark), ..
            }) = self.state.declaration(&self.run, global, Part::Kind)
            && matches!(
                self.held(Some(mark), type_, Held::Linear),
                Ok(Held::Ghost) | Err(Refusal::Stuck(_))
            )
        {
            self.erased_mention();
        }
        match self.mention_runs(global) {
            Ok(()) | Err(Refusal::Stuck(_)) => {}
            Err(Refusal::Wrong(wrong)) => return Err(wrong),
        }
        self.mention_in_cycle(global);
        Ok(type_)
    }

    /// The rule of a call: the type of the function is a function type of
    /// `count` binders, each argument has the type of its binder under the
    /// arguments before it, and the call has the result type under them
    /// all. `function` is the function, which the driver walked as
    /// `subject`. `argument` is given each binder as a `Parameter` and
    /// answers the value of the argument once it has the type of the
    /// binder. Every argument is answered: a driver that reads a source
    /// which leaves a binder out answers what it found for it, or the
    /// default the parameter carries.
    ///
    /// Each argument stands where its binder holds it: erased for a
    /// binder held `ghost` and for every binder of an erased function,
    /// and copied for one held `free`. A call of a function, not of a
    /// constructor or of a former, has a verdict (`action.rs`): one that
    /// is no term stands in no erased position, and gives a new value,
    /// which a statement names (rule 6 of Rules). So the function and
    /// each argument hold no such call themselves.
    ///
    /// # Errors
    ///
    /// `NotAFunction`, `ArgumentCount`, `NewValueInsideExpression`, the
    /// unknown the function type waits on, and what `argument` refuses.
    pub fn call<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        function: Typed<R::Unknown>,
        subject: &Subject,
        count: usize,
        argument: impl FnMut(&mut Self, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let holding = self.take_passing(&function).map_err(refusal)?;
        let function_type = function.type_();
        let called = self.value(&function).map_err(refusal)?;
        let (telescope, in_cycle, builds) = self.callee(called, function_type, subject, count)?;
        let (result, arguments, held) = match builds {
            Some(builds) => self.call_that_builds(telescope, builds, argument)?,
            None => self.call_of_function(called, function_type, telescope, in_cycle, argument)?,
        };
        let function = self.here(&function);
        let holding = match builds {
            Some(Builds::Constructor { parameters }) => Self::built_holds(
                held.into_iter()
                    .zip(0u32..)
                    .filter(|(_, position)| *position >= parameters)
                    .map(|(holding, position)| (position - parameters, holding)),
            ),
            _ => self.call_holds(holding).map_err(refusal)?,
        };
        let arguments: Vec<Term> = arguments.iter().map(|part| self.here(part)).collect();
        let typed = self.typed(node, result, holding, |builder| {
            builder.application(function, &arguments)
        });
        Ok(typed)
    }

    /// What is called, before its arguments: the binders of its type,
    /// the mention of a member of an open cycle it is, and whether it
    /// builds a value.
    fn callee(
        &mut self,
        function: Value<R::Unknown>,
        function_type: Value<R::Unknown>,
        subject: &Subject,
        count: usize,
    ) -> Rule<'s, (Telescope, Option<usize>, Option<Builds>), R> {
        let in_cycle = self.callee_in_cycle(function)?;
        let telescope = self.telescope(function_type)?;
        self.names_its_value(subject)?;
        self.take_subject(subject, SubjectKind::Callee);
        if (telescope.count - telescope.given) as usize != count {
            return Err(Wrong::ArgumentCount.into());
        }
        Ok((telescope, in_cycle, self.builds_a_value(function)?))
    }

    /// The application of a constructor or of a former, from its
    /// arguments on, apart from `call` as `call_of_function` is.
    #[inline(never)]
    fn call_that_builds<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        mut telescope: Telescope,
        builds: Builds,
        mut argument: impl FnMut(&mut Self, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Called<R::Unknown>, E> {
        let erased = self.telescope_kind(&telescope)? == Kind::Erased;
        let (parts, held) = self.fill(
            &mut telescope,
            (erased, Some(builds)),
            Given::Built,
            &mut argument,
            &mut |_, _, _, _, _| Ok(()),
        )?;
        Ok((self.result(&telescope).map_err(refusal)?, parts, held))
    }

    /// The rule of a call of what is no constructor and no former, from
    /// its arguments on: the verdict of the call, and what each binder
    /// that may hold a code address is given. It stands apart from `call`
    /// so that building a value, which nests once for each level of a
    /// term, holds none of its locals.
    #[inline(never)]
    fn call_of_function<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        function: Value<R::Unknown>,
        function_type: Value<R::Unknown>,
        mut telescope: Telescope,
        in_cycle: Option<usize>,
        mut argument: impl FnMut(&mut Self, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Called<R::Unknown>, E> {
        let kind = self.telescope_kind(&telescope)?;
        let erased = kind == Kind::Erased;
        let mut members = Vec::new();
        let (mut verdict, runs_action) =
            self.callee_verdict(function, function_type, kind, &mut members)?;
        // A key is called through as a binder its type calls through is:
        // each copy is given a known function (`language/values.md`,
        // Keys).
        let called = if erased {
            Vec::new()
        } else {
            let mut called = self.called_through(telescope.closure).map_err(refusal)?;
            called.extend(self.keys(&telescope).map_err(refusal)?);
            called
        };
        let mut given = Vec::new();
        // `end_cell` takes the mark of its cell at its binder of a
        // `Frame`.
        self.frame_binder = self.mark_binder(function, &telescope).map_err(refusal)?;
        let to = if kind == Kind::Tracked {
            Given::TrackedBinder
        } else {
            Given::Binder
        };
        let (parts, held) = self.fill(
            &mut telescope,
            (erased, None),
            to,
            &mut argument,
            &mut |check, position, mark, type_, value| {
                if erased {
                    return Ok(());
                }
                // An argument for a binder in the program that may hold a
                // code address is closed, and holds no action.
                match check.held(mark, type_, Held::Linear) {
                    Ok(Held::Ghost | Held::Tracked) => return Ok(()),
                    Ok(_) | Err(Refusal::Stuck(_)) => {}
                    Err(wrong) => return Err(wrong),
                }
                if !check.holds_code(type_)? {
                    return Ok(());
                }
                // An argument not known yet, as an instance the end of
                // its statement fills, is asked where it is known.
                if called.contains(&(position as u32)) {
                    let forced = check.state.force(&check.run, value)?;
                    if check.state.flexible(forced).is_some() {
                        check.oblige(Obligation::CalledThrough { value })?;
                        return Ok(());
                    }
                }
                let before = given.len();
                let known = check.known(value, &mut given)?;
                if called.contains(&(position as u32)) {
                    // A binder the type calls through is given a function
                    // that may stand in a type.
                    match known {
                        Verdict::Term => {}
                        Verdict::Undecided => {
                            for member in given.split_off(before) {
                                check.lean_here(member);
                            }
                        }
                        Verdict::NoTerm => check.called_through_not_known(),
                    }
                    return Ok(());
                }
                verdict = verdict.max(known);
                Ok(())
            },
        )?;
        members.append(&mut given);
        // What a binder the type calls through is given ends: the type
        // runs it (`language/theory.md`, rule 6 of Rules).
        for position in &called {
            if parts
                .get(*position as usize)
                .is_some_and(|part| part.holding().is_some())
            {
                self.called_through_may_not_end();
            }
        }
        self.called(kind, verdict, &members, runs_action);
        self.held_in_hand(function, &telescope).map_err(refusal)?;
        if let Some(mention) = in_cycle {
            let arguments = self.given(&telescope);
            self.called_in_cycle(mention, arguments).map_err(refusal)?;
        }
        let callee = self.state.force(&self.run, function).map_err(refusal)?;
        let arguments = self.given(&telescope);
        self.join_called(callee, arguments).map_err(refusal)?;
        if let Value::Local(local) = callee
            && let crate::rules::value::Origin::Join { .. } =
                self.state.region.locals[local.0].origin
        {
            self.join_point_called(local);
        }
        Ok((self.result(&telescope).map_err(refusal)?, parts, held))
    }

    /// Whether what is applied is a constructor or a former: its
    /// application is no call.
    /// What a callee builds a value with, where it does.
    fn builds_a_value(&mut self, function: Value<R::Unknown>) -> Result<Option<Builds>, Wrong> {
        let Value::Rigid(rigid) = self.state.force(&self.run, function)? else {
            return Ok(None);
        };
        let global = self.state.region.rigids[rigid.0].global();
        Ok(
            match self.state.declaration(&self.run, global, Part::Kind) {
                Some(Declaration::Constructor { .. }) => {
                    let former = self
                        .state
                        .former_of(&self.run, global)
                        .ok_or(Wrong::Malformed)?;
                    let parameters = self.state.parameters(&self.run, former)?;
                    Some(Builds::Constructor { parameters })
                }
                Some(Declaration::Former { .. }) => Some(Builds::Former),
                _ => None,
            },
        )
    }

    /// Gives each binder of a telescope that has no value the one
    /// `argument` answers for its position, counted from the first binder
    /// left, and its type. The argument stands where the binder holds
    /// it, and nowhere counted where `erased`; `to` says whether the
    /// binders are those of a call or the fields of a tuple. A binder written `linear` holds a value
    /// that is in the program at this instance. Beside the parts, what
    /// each holds that may not end where it builds a value: a field of a
    /// constructor or a tuple holds it below the value (`holds.rs`), and
    /// an argument of a former stands, so it holds nothing then.
    fn fill<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        telescope: &mut Telescope,
        (erased, builds): (bool, Option<Builds>),
        to: Given,
        argument: &mut (impl FnMut(&mut Self, Parameter<R::Unknown>) -> Result<A, E> + Send),
        given: &mut impl FnMut(
            &mut Self,
            usize,
            Option<Class>,
            Value<R::Unknown>,
            Value<R::Unknown>,
        ) -> Rule<'s, (), R>,
    ) -> Result<Filled<R::Unknown>, E> {
        let count = (telescope.count - telescope.given) as usize;
        // A value of a constructor holds its fields and no parameter of
        // its former: a parameter is given where nothing runs.
        let parameters = match builds {
            Some(Builds::Constructor { parameters }) => parameters as usize,
            _ => 0,
        };
        let first = telescope.given as usize;
        let mut parts: Vec<Option<Typed<R::Unknown>>> = Vec::with_capacity(count);
        let mut held = Vec::new();
        let mut last = Vec::new();
        // What each binder was given, and the telescope as it began, to
        // ask the types again under what is given last.
        let mut given_values = Vec::with_capacity(count);
        let began = *telescope;
        let placeholders = self.given_last.len();
        let frame_binder = self.frame_binder.take();
        for position in 0..count {
            let erased = erased || first + position < parameters;
            let (parameter, raised, computed) = self
                .argument_begins(telescope, position, erased, to)
                .map_err(refusal)?;
            let (mark, expected) = (parameter.mark, parameter.expected);
            let asked = parameter;
            let mut part = match argument(self, parameter)?.into() {
                Argument::Given(part) => part,
                Argument::Last => {
                    // A variable stands for it until it is given.
                    if computed.is_some() {
                        return Err(refusal(Wrong::Malformed));
                    }
                    let value = self.new_variable(expected.type_());
                    if let Value::Local(local) = value {
                        self.given_last.push(local);
                    }
                    given_values.push(value);
                    self.argument_ends(raised).map_err(refusal)?;
                    given(self, position, mark, expected.type_(), value)?;
                    if let Some(Builds::Constructor { .. }) = builds {
                        held.push(None);
                    }
                    self.give(telescope, value).map_err(refusal)?;
                    last.push((position, asked, erased));
                    parts.push(None);
                    continue;
                }
            };
            self.frame_taken = frame_binder == Some(first + position);
            // What a field holds that may not end is the value's, under
            // the field; an argument of a former stands (`holds.rs`).
            let holding = match builds {
                Some(_) => part.holding_taken(),
                None => None,
            };
            let value = self.value_at(&part, expected);
            self.frame_taken = false;
            let value = value?;
            if let Some(Builds::Constructor { .. }) = builds {
                held.push(holding);
            }
            if let Some(entry) = computed {
                self.constant_ends(entry, value, expected.type_());
            }
            self.argument_ends(raised).map_err(refusal)?;
            given(self, position, mark, expected.type_(), value)?;
            if mark == Some(Class::Linear) {
                self.oblige(Obligation::InProgram {
                    type_: expected.type_(),
                })
                .map_err(refusal)?;
            }
            given_values.push(value);
            self.give(telescope, value).map_err(refusal)?;
            parts.push(Some(part));
        }
        // What is given last is walked after the others, in a position of
        // its binder: what they bound in front stands before it. The types
        // are asked again under what is given, in a telescope of its own.
        if let Some(&(_, first, _)) = last.first() {
            let parameter = Parameter {
                last: true,
                before: true,
                ..first
            };
            if let Argument::Given(_) = argument(self, parameter)?.into() {
                return Err(refusal(Wrong::Malformed));
            }
            let mut real = self.telescope_anew(&began).map_err(refusal)?;
            let mut last = last.into_iter().peekable();
            for (position, &stood) in given_values.iter().enumerate() {
                let binder = self.parameter(&real).map_err(refusal)?;
                let Some(&(_, asked, erased)) = last.peek().filter(|(at, _, _)| *at == position)
                else {
                    // A binder given in its turn has the type it was given at.
                    if let Some(part) = &parts[position]
                        && part.type_() != binder
                    {
                        self.has_type(part.type_(), binder, |_| Ok::<_, E>(stood))?;
                    }
                    self.give(&mut real, stood).map_err(refusal)?;
                    continue;
                };
                last.next();
                let expected = self.expected(binder);
                let raised = self.raised();
                if erased {
                    self.enter_erased();
                } else {
                    self.enter_held(binder, asked.mark, to).map_err(refusal)?;
                }
                self.given_starts(matches!(to, Given::Built | Given::Field));
                let parameter = Parameter {
                    expected,
                    last: true,
                    ..asked
                };
                let Argument::Given(part) = argument(self, parameter)?.into() else {
                    return Err(refusal(Wrong::Malformed));
                };
                let value = self.value_at::<E>(&part, expected)?;
                self.argument_ends(raised).map_err(refusal)?;
                self.give(&mut real, value).map_err(refusal)?;
                parts[position] = Some(part);
            }
            *telescope = real;
        }
        self.given_last.truncate(placeholders);
        let parts = parts
            .into_iter()
            .map(|part| part.ok_or(Wrong::Malformed))
            .collect::<Result<_, _>>()
            .map_err(refusal)?;
        Ok((parts, held))
    }

    /// Refuses a call of the member stated `held` whose value is no name
    /// held in the program: only a value the program has in hand is
    /// filled by it. O(1).
    fn held_in_hand(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Result<(), Wrong> {
        let Value::Rigid(rigid) = self.state.force(&self.run, function)? else {
            return Ok(());
        };
        let global = self.state.region.rigids[rigid.0].global();
        if self.known_name(global) != Some(Known::Held) {
            return Ok(());
        }
        let given = self.given(telescope);
        let value = self
            .state
            .region
            .value(given.start + given.count - 1)
            .ok_or(Wrong::Malformed)?;
        let in_hand = match self.state.force(&self.run, value)? {
            Value::Local(local) => matches!(self.in_hand(local), Ok(true)),
            _ => false,
        };
        if in_hand {
            Ok(())
        } else {
            Err(Wrong::Fault(crate::rules::count::FaultKind::NotInHand))
        }
    }

    /// The position of the binder of a `Frame` where the callee is stated
    /// `end_cell`, which alone takes the mark of a cell in the frame.
    fn mark_binder(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Result<Option<usize>, Wrong> {
        let Value::Rigid(rigid) = self.state.force(&self.run, function)? else {
            return Ok(None);
        };
        let global = self.state.region.rigids[rigid.0].global();
        if self.known_name(global) != Some(Known::EndCell) {
            return Ok(None);
        }
        let mut telescope = *telescope;
        while telescope.given < telescope.count {
            let position = telescope.given as usize;
            let binder = self.parameter(&telescope)?;
            if self.known_head(binder)? == Some(Known::Frame) {
                return Ok(Some(position));
            }
            self.bind(&mut telescope)?;
        }
        Ok(None)
    }

    /// A part asked at a type: it was walked where the rule entered for
    /// it, and has that type, by identity where the driver checked it
    /// against the type asked and by the rule of a type found where a
    /// type is expected otherwise. Its value is read only where that
    /// rule reads it, a type of a marked sort.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and the unknown the comparison waits on.
    pub(crate) fn part_at<E: From<Refusal<R::Unknown>>>(
        &mut self,
        part: &Typed<R::Unknown>,
        expected: Expected<R::Unknown>,
    ) -> Result<(), E> {
        self.take(part).map_err(refusal)?;
        if part.type_() != expected.type_() {
            // A comparison that meets an unknown is kept to be asked
            // again, as `checked` keeps one.
            let compared = self.has_type(part.type_(), expected.type_(), |check| {
                check.value(part).map_err(Refusal::from)
            });
            match compared {
                Err(Refusal::Stuck(on)) => {
                    R::comparison_stuck(self, part.type_(), expected.type_(), on)
                        .map_err(E::from)?;
                }
                other => other.map_err(E::from)?,
            }
        }
        Ok(())
    }

    /// A part asked at a type, as `part_at`, for a rule that reads its
    /// value: an argument a telescope is given, a side of an `ap`, the
    /// value a statement binds.
    ///
    /// # Errors
    ///
    /// As `part_at`.
    pub(crate) fn value_at<E: From<Refusal<R::Unknown>>>(
        &mut self,
        part: &Typed<R::Unknown>,
        expected: Expected<R::Unknown>,
    ) -> Result<Value<R::Unknown>, E> {
        self.part_at::<E>(part, expected)?;
        self.value(part).map_err(refusal)
    }

    /// A telescope over the binders of another, with a frame of its own,
    /// given what the other was given when it began.
    fn telescope_anew(&mut self, began: &Telescope) -> Result<Telescope, Wrong> {
        let mut again = *began;
        again.frame = self.state.region.frame(began.outside, began.count as usize);
        again.given = 0;
        let from = self.state.region.frames[began.frame.0].start;
        for at in 0..began.given {
            let value = self.state.region.value(from + at).ok_or(Wrong::Malformed)?;
            self.give(&mut again, value)?;
        }
        Ok(again)
    }

    /// Whether a value is a variable that stands for an argument given
    /// last, while the other arguments of its call are walked: what a
    /// driver searches for leaves it open.
    #[must_use]
    pub fn stands_for_last(&self, value: Value<R::Unknown>) -> bool {
        matches!(value, Value::Local(local) if self.given_last.contains(&local))
    }

    /// Which binders of a telescope, from where it is, a driver gives
    /// last, given which it leaves out: each binder of class `tracked`
    /// left out, each binder left out that the type of one given last
    /// reads, and each binder left out whose type reads one given last,
    /// but none that a binder given in its turn reads. None where no
    /// binder of class `tracked` is left out, which costs a walk of the
    /// types;
    /// otherwise O(the binders squared), each a walk of a type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn given_last(
        &mut self,
        telescope: &Telescope,
        left_out: &[bool],
    ) -> Result<Option<Vec<bool>>, Wrong> {
        let mut walk = self.telescope_anew(telescope)?;
        let mut locals = Vec::new();
        let mut types = Vec::new();
        let mut last = Vec::new();
        while walk.given < walk.count {
            let position = locals.len();
            let binder = self.next_binder(&walk)?;
            let type_ = self.parameter(&walk)?;
            let token = left_out.get(position) == Some(&true)
                && !binder.constant
                && matches!(self.class_of(type_), Ok(class)
                    if class.in_program == crate::rules::class::Answer::No
                        && class.used_once == crate::rules::class::Answer::Yes);
            last.push(token);
            types.push(type_);
            let Value::Local(local) = self.bind(&mut walk)? else {
                return Err(Wrong::Malformed);
            };
            locals.push(local);
        }
        if !last.contains(&true) {
            return Ok(None);
        }
        let mut reads = Vec::with_capacity(types.len());
        for (position, &type_) in types.iter().enumerate() {
            let mut read = Vec::new();
            for (before, &local) in locals[..position].iter().enumerate() {
                if self.names_local(type_, local)? {
                    read.push(before);
                }
            }
            reads.push(read);
        }
        // What a binder given last reads and is left out goes last too,
        // the last first, so the reads of each are known.
        for position in (0..types.len()).rev() {
            if last[position] {
                for &read in &reads[position] {
                    if left_out.get(read) == Some(&true) {
                        last[read] = true;
                    }
                }
            }
        }
        // A binder left out whose type reads one given last is asked
        // after it.
        for position in 0..types.len() {
            if !last[position]
                && left_out.get(position) == Some(&true)
                && reads[position].iter().any(|&read| last[read])
            {
                last[position] = true;
            }
        }
        // None that a binder given in its turn reads.
        for position in 0..types.len() {
            if !last[position] {
                for &read in &reads[position] {
                    last[read] = false;
                }
            }
        }
        Ok(Some(last))
    }

    /// The next binder of a telescope as a parameter, and where its
    /// argument stands.
    fn argument_begins(
        &mut self,
        telescope: &Telescope,
        position: usize,
        erased: bool,
        to: Given,
    ) -> Result<Begun<R::Unknown>, Wrong> {
        let binder = self.next_binder(telescope)?;
        let mark = binder.mark;
        let expected = self.parameter(telescope)?;
        let default = self.default_of(telescope)?;
        // A key of a call that is compiled, and a binder chosen at
        // compile time, is given a value the checker computes
        // (`constant.rs`).
        let compiled = !erased && to == Given::Binder && self.compiled_here(telescope.kind());
        // Each argument in the program of a function the checker runs is
        // a value it computes (`language/values.md`, Functions the
        // checker runs).
        let checked = telescope.kind() == Some(Kind::Checked)
            && !matches!(mark, Some(Class::Ghost | Class::Tracked));
        let mut computed = None;
        if erased {
            self.enter_erased();
        } else if compiled
            && (binder.constant || checked || self.chosen_at_compile_time(expected)?)
        {
            computed = Some(self.enter_constant(expected, Computes::Always));
        } else {
            self.enter_held(expected, mark, to)?;
        }
        self.given_starts(matches!(to, Given::Built | Given::Field));
        let parameter = Parameter {
            position,
            expected: self.expected(expected),
            mark,
            erased,
            default,
            last: false,
            before: false,
        };
        Ok((parameter, self.raised(), computed))
    }

    /// The end of an argument. What a call that is no term gives has a
    /// name: it is no part of a value given to a binder.
    fn argument_ends(&mut self, raised: Raised) -> Result<(), Wrong> {
        self.given_starts(false);
        self.leave();
        if self.verdict_since(raised) == Verdict::NoTerm {
            return Err(Wrong::NewValueInsideExpression);
        }
        Ok(())
    }

    /// The rule of a tuple: the type expected is a tuple type of `count`
    /// fields, and each field has the type of its binder under the fields
    /// before it. `field` is given a position and the type expected there,
    /// and answers the value of the field once it has that type. The
    /// answer is the tuple as a value.
    ///
    /// # Errors
    ///
    /// `TupleUnexpected`, `FieldCount`, the unknown the type waits on, and
    /// what `field` refuses.
    pub fn tuple<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        count: usize,
        mut field: impl FnMut(&mut Self, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let mut telescope = match self.weak_head(expected.type_()).map_err(refusal)? {
            Value::TupleType(closure) => self.telescope_of(closure).map_err(refusal)?,
            // A proof of an equality that stands for a tuple of them.
            other => match self.equality(other).map_err(refusal)? {
                Some(_) => match self.record(other).map_err(refusal)? {
                    Some(Record {
                        telescope: Some(telescope),
                        ..
                    }) => telescope,
                    _ => return Err(self.refuse(other, Wrong::TupleUnexpected).into()),
                },
                None => return Err(self.refuse(other, Wrong::TupleUnexpected).into()),
            },
        };
        let skipped = telescope.given;
        if (telescope.count - skipped) as usize != count {
            return Err(refusal(Wrong::FieldCount));
        }
        let (parts, held) = self.fill(
            &mut telescope,
            (false, Some(Builds::Constructor { parameters: 0 })),
            Given::Field,
            &mut field,
            &mut |_, _, _, _, _| Ok(()),
        )?;
        let holding = Self::built_holds(
            held.into_iter()
                .zip(0u32..)
                .map(|(holding, field)| (field, holding)),
        );
        let fields: Vec<Term> = parts.iter().map(|part| self.here(part)).collect();
        let typed = self.typed(node, expected.type_(), holding, |builder| {
            builder.tuple(&fields)
        });
        Ok(typed)
    }

    /// What a type is to a number written at it
    /// (`language/values.md`, Literals). O(1) past the head of the type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn numeric(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Numeric, R> {
        let head = self.weak_head(type_)?;
        if let Some(unknown) = self.state.flexible(head) {
            return Err(Refusal::Stuck(unknown));
        }
        let Value::Rigid(rigid) = head else {
            return Ok(Numeric::Other);
        };
        let node = self.state.region.rigids[rigid.0];
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        Ok(match self.known_name(node.global()) {
            Some(Known::Natural) => Numeric::Natural,
            Some(Known::Integer { .. }) => Numeric::Integer,
            Some(Known::Part) => Numeric::Part,
            Some(Known::Rational) => Numeric::Rational,
            Some(Known::FixedInteger { sign, width }) if arguments.count == 2 => {
                let mut numbers = [None; 2];
                for (position, of) in [(0, sign), (1, width)] {
                    let of = self.companion(node.global(), of)?;
                    let argument = self
                        .state
                        .region
                        .value(arguments.start + position)
                        .ok_or(Wrong::Malformed)?;
                    let argument = self.weak_head(argument)?;
                    if let Value::Rigid(written) = argument {
                        let written = self.state.region.rigids[written.0];
                        if let Some(Declaration::Constructor { number, .. }) = self
                            .state
                            .declaration(&self.run, written.global(), Part::Kind)
                            && let Some(former) = self.state.former_of(&self.run, written.global())
                            && self.state.same_global(former, of)
                        {
                            numbers[position as usize] = Some(number);
                        }
                    }
                }
                Numeric::Fixed {
                    signed: numbers[0].map(|sign| sign == 1),
                    bits: numbers[1].map(|width| 8 << width),
                }
            }
            Some(Known::Former {
                table: Some(luminus_terms::Table::Float),
                ..
            }) if arguments.count == 1 => {
                let precision = self
                    .state
                    .region
                    .value(arguments.start)
                    .ok_or(Wrong::Malformed)?;
                let precision = self.weak_head(precision)?;
                Numeric::Float {
                    double: self
                        .state
                        .constructor_of(&self.run, precision)?
                        .map(|(_, number)| number == 1),
                }
            }
            _ => Numeric::Other,
        })
    }

    /// The unknown the sign or the width of an integer type waits on,
    /// where one does: a number written at the type waits with it.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn numeric_waits(&mut self, type_: Value<R::Unknown>) -> Result<Option<R::Unknown>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        if !matches!(
            self.known_name(node.global()),
            Some(Known::FixedInteger { .. })
        ) {
            return Ok(None);
        }
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        for position in 0..arguments.count {
            let argument = self
                .state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)?;
            if let Some(unknown) = self.waits_on(argument)? {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// The rule of a number: its type is the `Natural` and it is not
    /// below zero, or an integer type of a closed sign and width that
    /// it fits. O(the words of the number).
    ///
    /// # Errors
    ///
    /// `NoNumber` where the type is none of those, `Mismatch` for a
    /// number below zero at the `Natural`, `DoesNotFit`, and the
    /// unknown the type waits on.
    pub fn number(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        negative: bool,
        magnitude: &[u32],
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let type_ = expected.type_();
        self.number_fits(type_, negative, magnitude)?;
        // The type of a `Natural` is written as the `type` itself, which
        // is what evaluation reads of it.
        let stated = match self.numeric(type_)? {
            Numeric::Natural => self.weak_head(type_)?,
            _ => type_,
        };
        let sort = Value::sort(None);
        let stated = self.stated(node, stated, sort, |form| match form {
            Form::Number { type_, .. } => Some(type_),
            _ => None,
        })?;
        Ok(self.typed(node, type_, None, |builder| {
            builder.number(stated, negative, magnitude)
        }))
    }

    /// Whether a number fits a type: a `Natural` is no number below
    /// zero, and an integer type holds it in its width.
    fn number_fits(
        &mut self,
        type_: Value<R::Unknown>,
        negative: bool,
        magnitude: &[u32],
    ) -> Rule<'s, (), R> {
        use luminus_structures::natural;
        match self.numeric(type_)? {
            Numeric::Natural if negative => Err(Wrong::Mismatch.into()),
            Numeric::Natural => Ok(()),
            Numeric::Fixed {
                signed: Some(signed),
                bits: Some(bits),
            } => {
                let fits = match (signed, negative) {
                    (false, false) => natural::bits(magnitude) <= u64::from(bits),
                    (false, true) => false,
                    (true, false) => natural::bits(magnitude) < u64::from(bits),
                    // The lowest value is one further from zero than
                    // the highest.
                    (true, true) => {
                        let before =
                            natural::difference(magnitude, &[1]).ok_or(Wrong::Malformed)?;
                        natural::bits(&before) < u64::from(bits)
                    }
                };
                if fits {
                    Ok(())
                } else {
                    Err(Wrong::DoesNotFit.into())
                }
            }
            Numeric::Integer
            | Numeric::Fixed { .. }
            | Numeric::Part
            | Numeric::Rational
            | Numeric::Float { .. }
            | Numeric::Other => Err(Wrong::NoNumber.into()),
        }
    }

    /// The rule of a list: its type is the `List` at a type, and each
    /// value has that type, standing where the first field of the
    /// constructor that prepends holds it. `item` is given a position
    /// and the type expected there. O(the values), in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no `List`, the unknown it
    /// waits on, and what `item` refuses.
    pub fn list<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        count: usize,
        mut item: impl FnMut(&mut Self, usize, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let type_ = expected.type_();
        let head = self.weak_head(type_).map_err(refusal)?;
        if let Some(unknown) = self.state.flexible(head) {
            return Err(Refusal::Stuck(unknown).into());
        }
        let rigid = match head {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0],
            other => return Err(self.refuse(other, Wrong::ListUnexpected).into()),
        };
        let (Some(Known::List), Some(parameters)) =
            (self.known_name(rigid.global()), rigid.arguments)
        else {
            return Err(self.refuse(head, Wrong::ListUnexpected).into());
        };
        let prepend = self
            .state
            .constructor_mention(&self.run, rigid.mention, 1)
            .ok_or(Wrong::Malformed)
            .map_err(refusal)?;
        let declared = self
            .state
            .declared_type(&self.run, prepend)
            .map_err(refusal)?;
        let mut telescope = self.telescope(declared)?;
        let of = self
            .state
            .region
            .value(parameters.start)
            .ok_or(Wrong::Malformed)
            .map_err(refusal)?;
        self.give(&mut telescope, of).map_err(refusal)?;
        let mark = self.next_binder(&telescope).map_err(refusal)?.mark;
        let of_item = self.parameter(&telescope).map_err(refusal)?;
        let mut items = Vec::with_capacity(count);
        for position in 0..count {
            self.enter_held(of_item, mark, Given::Built)
                .map_err(refusal)?;
            self.given_starts(true);
            let raised = self.raised();
            let asked = self.expected(of_item);
            let part = item(self, position, asked)?;
            self.part_at::<E>(&part, asked)?;
            self.argument_ends(raised).map_err(refusal)?;
            if mark == Some(Class::Linear) {
                self.oblige(Obligation::InProgram { type_: of_item })
                    .map_err(refusal)?;
            }
            items.push(part);
        }
        let sort = Value::sort(None);
        let stated = self
            .stated(node, head, sort, |form| match form {
                Form::List { type_, .. } => Some(type_),
                _ => None,
            })
            .map_err(E::from)?;
        let items: Vec<Term> = items.iter().map(|part| self.here(part)).collect();
        Ok(self.typed(node, type_, None, |builder| builder.list(stated, &items)))
    }

    /// The rule of an array where code runs (`language/memory.md`,
    /// Arrays): its type is `Array(T, n)`, `n` the number of its items
    /// or, where one item is `repeated`, a closed number written out; the
    /// type of its cells, `cells`, is the `List` of `Content(T)` the
    /// array fits; each item is a `T`, held as a field of the array is,
    /// and a repeated one at class `free`, since it is taken `n` times.
    /// O(the items), in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no array, `Mismatch` where the
    /// count or the cells differ, the unknown it waits on, and what
    /// `item` refuses.
    pub fn array<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        cells: Value<R::Unknown>,
        count: usize,
        repeated: bool,
        mut item: impl FnMut(&mut Self, usize, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let type_ = expected.type_();
        let head = self.weak_head(type_).map_err(refusal)?;
        if let Some(unknown) = self.state.flexible(head) {
            return Err(Refusal::Stuck(unknown).into());
        }
        let Some((
            Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            },
            arguments,
        )) = self.known_applied(head).map_err(refusal)?
        else {
            return Err(self.refuse(head, Wrong::ListUnexpected).into());
        };
        let [held, length] = arguments[..] else {
            return Err(Refusal::from(Wrong::Malformed).into());
        };
        if repeated && count != 1 {
            return Err(Refusal::from(Wrong::Malformed).into());
        }
        let closed = self.natural_form(length).map_err(refusal)?;
        let stated_count = luminus_structures::natural::from_word(count as u64);
        if closed.rest.is_some() || (!repeated && closed.closed != stated_count) {
            return Err(Refusal::from(Wrong::Mismatch).into());
        }
        self.fits(head, cells).map_err(E::from)?;
        let mark = repeated.then_some(Class::Free);
        let mut items = Vec::with_capacity(count);
        for position in 0..count {
            self.enter_held(held, mark, Given::Built).map_err(refusal)?;
            self.given_starts(true);
            let raised = self.raised();
            let asked = self.expected(held);
            let part = item(self, position, asked)?;
            self.part_at::<E>(&part, asked)?;
            self.argument_ends(raised).map_err(refusal)?;
            items.push(part);
        }
        let sort = Value::sort(None);
        let type_term = self
            .stated(node, head, sort, |form| match form {
                Form::Array { type_, .. } => Some(type_),
                _ => None,
            })
            .map_err(E::from)?;
        // A repeated item is taken as many times as a closed number
        // written out says, which evaluation reads off the term.
        if repeated
            && !matches!(
                self.run.root().form(type_term),
                Form::Application { arguments, .. }
                    if arguments.iter().nth(1).is_some_and(|count| matches!(self.run.root().form(count), Form::Number { .. }))
            )
        {
            return Err(Refusal::from(Wrong::Mismatch).into());
        }
        let cells_term = self
            .stated(node, cells, sort, |form| match form {
                Form::Array { cells, .. } => Some(cells),
                _ => None,
            })
            .map_err(E::from)?;
        let items: Vec<Term> = items.iter().map(|part| self.here(part)).collect();
        Ok(self.typed(node, head, None, |builder| {
            builder.array(type_term, cells_term, &items, repeated)
        }))
    }

    /// The rule of a list of cells seen as an array (`language/memory.md`,
    /// The length of a content): `type_` answers the array type,
    /// `Array(T, n)`; `statement` the mention of a member stated
    /// `array_length`; `cells` the list, where the array stands, whose
    /// type the array type fits; and `length` is given the type
    /// `statement` gives at `T`, `n` and the list, where nothing is
    /// counted. The value is the list's. O(1) beside the parts.
    ///
    /// # Errors
    ///
    /// `NotAType`, `KnownShape` where the statement is no `array_length`,
    /// `Mismatch` where the cells or the proof are of another type, and
    /// what the parts refuse.
    pub fn sized<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        type_: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        statement: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        cells: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E> + Send,
        length: impl FnOnce(&mut Self, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.enter_erased();
        let stated = (|| {
            let type_ = type_(self)?;
            self.take(&type_).map_err(Refusal::from)?;
            self.is_sort(type_.type_())?;
            let statement = statement(self)?;
            self.take(&statement).map_err(Refusal::from)?;
            Ok::<_, E>((type_, statement))
        })();
        self.leave();
        let (type_, statement) = stated?;
        let array = self.value(&type_).map_err(refusal)?;
        let Some((
            Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            },
            arguments,
        )) = self.known_applied(array).map_err(refusal)?
        else {
            return Err(Refusal::from(Wrong::Mismatch).into());
        };
        let [held, count] = arguments[..] else {
            return Err(Refusal::from(Wrong::Malformed).into());
        };
        let known = self.value(&statement).map_err(refusal)?;
        let Value::Rigid(rigid) = self.weak_head(known).map_err(refusal)? else {
            return Err(Refusal::from(Wrong::KnownShape).into());
        };
        let rigid = self.state.region.rigids[rigid.0];
        if rigid.arguments.is_some() || self.known_name(rigid.global()) != Some(Known::ArrayLength)
        {
            return Err(Refusal::from(Wrong::KnownShape).into());
        }
        let cells = cells(self)?;
        self.take(&cells).map_err(Refusal::from)?;
        self.fits(array, cells.type_()).map_err(E::from)?;
        let list = self.value(&cells).map_err(refusal)?;
        let mut telescope = self.telescope(statement.type_())?;
        for given in [held, count, list] {
            self.give(&mut telescope, given).map_err(refusal)?;
        }
        let proved = self.result(&telescope).map_err(refusal)?;
        self.enter_erased();
        let asked = self.expected(proved);
        let proof = length(self, asked);
        self.leave();
        let proof = proof?;
        self.part_at::<E>(&proof, asked)?;
        let parts = [&type_, &cells, &proof, &statement].map(|part| self.here(part));
        Ok(self.typed(node, array, None, |builder| {
            builder.sized(parts[0], parts[1], parts[2], parts[3])
        }))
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
        node: Over<'s, R>,
        value: Typed<R::Unknown>,
        subject: &Subject,
        field: u32,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let holding = self.take_passing(&value)?;
        let value_type = value.type_();
        let whole = self.value(&value)?;
        let (mark, type_) = self.field_type(value_type, whole, field)?;
        // A field of a proof is read only where it is a proposition.
        if self.is_proposition(value_type)? && !self.is_proposition(type_)? {
            return Err(Wrong::Fault(crate::rules::count::FaultKind::DataOutOfProof).into());
        }
        self.names_its_value(subject)?;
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
            builder.projection(part, field)
        });
        Ok(typed)
    }

    /// The mark and the type of a field of a value of a record type,
    /// under the fields before it. O(the fields before it).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn field_type(
        &mut self,
        value_type: Value<R::Unknown>,
        whole: Value<R::Unknown>,
        field: u32,
    ) -> Rule<'s, (Option<Class>, Value<R::Unknown>), R> {
        let record = self.record_or_refuse(value_type)?;
        let (Some(mut telescope), true) = (record.telescope, field < record.fields()) else {
            return Err(Wrong::FieldCount.into());
        };
        for before in 0..field {
            let projected = self.state.project(&self.run, whole, before)?;
            self.give(&mut telescope, projected)?;
        }
        let mark = self.next_binder(&telescope)?.mark;
        Ok((mark, self.parameter(&telescope)?))
    }

    /// The value of a type that has one value, built: a tuple type or a
    /// `type` of one constructor, each field of which is built so. None
    /// for any other type: a proposition and a token have one value and
    /// no term that builds it, and so has a function type into such a
    /// type, which has no body to build here. Whether a type has one value
    /// is `OneValue` (`convert.rs`). O(the fields, at every depth).
    ///
    /// # Errors
    ///
    /// The unknown the type or the type of a field waits on.
    pub fn one_value(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        self.one_value_inside(type_, &mut Vec::new())
    }

    fn one_value_inside(
        &mut self,
        type_: Value<R::Unknown>,
        inside: &mut Vec<Global>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let type_ = self.weak_head(type_)?;
        if let Some(unknown) = self.state.flexible(type_) {
            return Err(Refusal::Stuck(unknown));
        }
        let Some(mut record) = self.record(type_)? else {
            return Ok(None);
        };
        // A record met again inside its own fields has no value built
        // this way.
        if let Some(constructor) = record.constructor {
            if inside
                .iter()
                .any(|other| self.state.same_global(*other, constructor.global()))
            {
                return Ok(None);
            }
            inside.push(constructor.global());
        }
        // A tuple holds its fields alone: what its telescope was given
        // before them (the frames of the row of an `Equal`) is no field.
        let before = record
            .telescope
            .as_ref()
            .map_or(0, |telescope| telescope.given);
        let mut whole = true;
        for _ in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::Malformed.into());
            };
            let field = self.parameter(telescope)?;
            let Some(value) = self.nested(|check| check.one_value_inside(field, inside))? else {
                whole = false;
                break;
            };
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::Malformed.into());
            };
            self.give(telescope, value)?;
        }
        if record.constructor.is_some() {
            inside.pop();
        }
        if !whole {
            return Ok(None);
        }
        let given = record.telescope.map(|telescope| self.given(&telescope));
        Ok(Some(match record.constructor {
            Some(constructor) => self.state.region.rigid(RigidNode {
                arguments: given.filter(|given| given.count > 0),
                ..constructor
            }),
            None => self
                .state
                .region
                .tuple(given.map_or(Arguments::NONE, |given| Arguments {
                    start: given.start + before,
                    count: given.count - before,
                })),
        }))
    }

    /// Opens the frame of a sequence that binds `slots` names, inside an
    /// environment. O(1) in time, and one slot of the region for each
    /// name.
    pub(crate) fn names(&mut self, environment: Environment, slots: usize) -> Names {
        let frame = self.state.region.frame(environment, slots);
        Names {
            outside: environment,
            frame,
            start: self.state.region.frames[frame.0].start,
            given: 0,
            slots: slots as u32,
        }
    }

    /// Gives the next name of a sequence a binding of a type and a value.
    pub(crate) fn give_name(
        &mut self,
        sequence: &mut Names,
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let binding = self.state.region.binding(type_, value);
        self.give_value(sequence, binding)?;
        Ok(binding)
    }

    /// Gives the next name of a sequence what it stands for.
    /// Makes room for `names` more names in a sequence that is being
    /// written: where it takes fewer, a frame at least twice as large
    /// goes on inside it, so n names cost O(n) slots. A sequence read
    /// from a finished term states its names and is never given room.
    pub fn room(&mut self, sequence: &mut Sequence<R::Unknown>, names: usize) {
        self.room_in(&mut sequence.names, names);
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
        value: Value<R::Unknown>,
    ) -> Result<(), Wrong> {
        if sequence.given == sequence.slots {
            return Err(Wrong::Malformed);
        }
        self.state
            .region
            .give(sequence.start + sequence.given, value);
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
        node: Over<'s, R>,
        expected: Option<Expected<R::Unknown>>,
        slots: usize,
    ) -> Sequence<R::Unknown> {
        let environment = self.run.writing().environment(node);
        Sequence {
            outside: environment,
            names: self.names(environment, slots),
            expected,
            owes: false,
            writes: <R::Writing as Writing>::WRITES
                && <R::Writing as Writing>::existing(node).is_none(),
            written: Statements::default(),
            opened: Vec::new(),
            depth: self.run.writing().depth(),
        }
    }

    /// The rule of a statement that binds one name: its type, where it
    /// writes one, is a type, and its value has that type; the name is a
    /// binding of that type and value from the next statement on. The
    /// rule is `bind_type`, the walk of the value, then `bind_value`, so
    /// that a driver may bind other names of the sequence in front of
    /// this statement while it walks the value.
    ///
    /// The value stands where the name holds it, by the mark of the
    /// statement and the class of the type. Where the value is, or runs,
    /// a call that is no term, the name is a new value, known by its type
    /// alone (`language/syntax.md`, Blocks). The value of a `constant`
    /// is one the checker computes (`constant.rs`), and its name is
    /// closed.
    ///
    /// # Errors
    ///
    /// `NotAType`, and what `declared` refuses.
    pub fn bind_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        mark: Option<Class>,
        constant: bool,
        declared: impl FnOnce(&mut Self, Environment) -> Result<Option<Typed<R::Unknown>>, E> + Send,
    ) -> Result<Binding<R::Unknown>, E> {
        let inside = self.run.writing().environment(node);
        self.enter_erased();
        let written = declared(self, inside).and_then(|declared| {
            if let Some(declared) = &declared {
                self.take(declared).map_err(refusal)?;
            }
            Ok(declared)
        });
        self.leave();
        let written = written?;
        let declared = match &written {
            Some(written) => {
                self.is_sort(written.type_())?;
                Some(self.value(written).map_err(refusal)?)
            }
            None => None,
        };
        let raised = self.raised();
        let entry = self.entry();
        let untyped = match (constant, declared) {
            (true, type_) => {
                let type_ = type_.unwrap_or(Value::sort(None));
                let entry = self.enter_constant(type_, crate::rules::count::Computes::Always);
                return Ok(Binding {
                    mark,
                    constant,
                    entry,
                    declared,
                    written,
                    raised,
                    untyped: None,
                });
            }
            (false, Some(type_)) => {
                self.enter_held(type_, mark, Given::Name).map_err(refusal)?;
                None
            }
            (false, None) => {
                // The value stands where its type says, once it is found.
                let subject = self.subject();
                Some((subject, self.enter_untyped()))
            }
        };
        Ok(Binding {
            mark,
            constant,
            entry,
            declared,
            written,
            raised,
            untyped,
        })
    }

    /// The second half: the value was walked, in the position the first
    /// half entered, at the type declared where there is one. The answer
    /// is the binding; the name's binder is open in the writer, named
    /// `name`, and the writer stands inside it.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and what the class of the type refuses
    /// of the mark.
    pub fn bind_value(
        &mut self,
        sequence: &mut Sequence<R::Unknown>,
        binding: Binding<R::Unknown>,
        mut value: Typed<R::Unknown>,
        name: Option<Name>,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        let holding = self.holds_bound(&mut value)?;
        let type_ = match binding.declared {
            Some(declared) => declared,
            None => value.type_(),
        };
        let taken = self.value_at::<Refusal<R::Unknown>>(&value, self.expected(type_));
        let mark = binding.mark;
        if binding.constant
            && let Ok(computed) = taken
        {
            self.constant_ends(binding.entry, computed, type_);
        }
        match binding.untyped {
            None => self.leave(),
            Some((subject, counted)) => {
                self.leave_untyped(counted);
                self.take_subject(&subject, SubjectKind::Held { type_, mark });
            }
        }
        let bound = taken?;
        if let Some(mark) = mark {
            self.oblige(Obligation::Fits { mark, type_ })?;
        }
        // The calls of the value stay those of the block around: what
        // holds a new value gives one.
        let verdict = self.verdict_since(binding.raised);
        let members = self.undecided_since(binding.raised).to_vec();
        let named = self.name_value(
            &mut sequence.names,
            (mark, binding.constant, binding.entry),
            type_,
            bound,
            verdict,
            &members,
        )?;
        self.local_holds(named, holding);
        if <R::Writing as Writing>::WRITES && sequence.writes {
            let at = sequence.next_at();
            let stated = match &binding.written {
                Some(written) => self.statement_part(at, 0, written)?,
                None => {
                    let written = R::written_back(self, type_, Value::sort(None), &[])?;
                    self.statement_written(at, written, Value::sort(None))?
                }
            };
            let value = self.statement_part(at, 0, &value)?;
            sequence.push_written(luminus_terms::Bound::Bind {
                type_: stated,
                mark,
                constant: binding.constant,
                value,
            });
            self.named_in(sequence, name);
        }
        Ok(named)
    }

    /// The term of a part of a statement, as it stands where the statement
    /// does, `under` more binders of the statement's own names: taken from
    /// where the sequence says the statement stands, so that no binder the
    /// writer opened since, its own name's included, raises it too far.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was made under more binders than that.
    pub(crate) fn statement_part(
        &mut self,
        at: StatementAt,
        under: u32,
        typed: &Typed<R::Unknown>,
    ) -> Result<luminus_terms::Term, Wrong> {
        self.statement_term(at, under, typed.term, typed.made.depth, typed.type_)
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
        type_: Value<R::Unknown>,
    ) -> Result<luminus_terms::Term, Wrong> {
        let depth = self.run.writing().depth();
        self.statement_term(at, 0, term, depth, type_)
    }

    fn statement_term(
        &mut self,
        at: StatementAt,
        under: u32,
        term: luminus_terms::Term,
        made: u32,
        type_: Value<R::Unknown>,
    ) -> Result<luminus_terms::Term, Wrong> {
        let Some((term, unknown)) = self.run.writing().raise_to(term, made, at.0 + under) else {
            return Err(Wrong::Misplaced);
        };
        if let Some(unknown) = unknown {
            self.run.made(unknown, type_);
        }
        Ok(term)
    }

    /// Opens, in the writer, the binder of the next name of a sequence a
    /// rule writes, and stands the writer inside it.
    pub(crate) fn named_in(&mut self, sequence: &mut Sequence<R::Unknown>, name: Option<Name>) {
        let Some(node) = <R::Writing as Writing>::fresh() else {
            return;
        };
        let writing = self.run.writing();
        if let Some(variable) = writing.bind(node) {
            sequence.written.names.push((variable, name));
        }
        writing.stand_in(node, sequence.inside());
    }

    /// The name of a statement: a binding of the value, a binding that
    /// leans on members not decided yet, or a new value.
    pub(crate) fn name_value(
        &mut self,
        sequence: &mut Names,
        (mark, constant, entry): (Option<Class>, bool, crate::rules::count::Entry),
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
        verdict: Verdict,
        members: &[crate::rules::action::Leaned<R::Unknown>],
    ) -> Result<Value<R::Unknown>, Wrong> {
        let name = match verdict {
            Verdict::NoTerm => {
                let variable = self.state.region.local(type_);
                self.give_value(sequence, variable)?;
                variable
            }
            Verdict::Term | Verdict::Undecided => self.give_name(sequence, type_, value)?,
        };
        if let (Verdict::Undecided, Value::Local(local)) = (verdict, name) {
            let kept = &mut self.state.region.provisional;
            let start = kept.len() as u32;
            kept.extend_from_slice(members);
            let end = kept.len() as u32;
            self.state.region.locals[local.0].provisional = Some((start, end));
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
    /// field of the value. `bound` is told each binding, and answers its
    /// name. The value is what the driver walked as `subject`, and each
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
        sequence: &mut Sequence<R::Unknown>,
        value: Typed<R::Unknown>,
        subject: &Subject,
        count: usize,
        mut bound: impl FnMut(&mut Self, usize, Value<R::Unknown>) -> Option<Name>,
    ) -> Rule<'s, (), R> {
        // A statement that opens a value takes what holds a frame mark:
        // its names are the mark and what goes with it.
        self.frame_taken = true;
        let taken = self.take(&value);
        self.frame_taken = false;
        taken?;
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
        let expected = match sequence.expected {
            Some(expected) if self.waits_on(expected.type_())?.is_none() => Some(expected.type_()),
            _ => None,
        };
        let of_proof = self.is_proposition(value_type)?;
        let into_data = of_proof
            && match expected {
                Some(expected) => !self.is_proposition(expected)?,
                None => false,
            };
        self.room(sequence, count);
        if <R::Writing as Writing>::WRITES && sequence.writes {
            let value = self.statement_part(sequence.next_at(), 0, &value)?;
            sequence.push_written(luminus_terms::Bound::Open {
                value,
                count: count as u32,
            });
        }
        // A variable with no value is opened into variables, and is
        // defined as their constructor to the end of the sequence: a
        // path of it then reads what a branch learns of its names
        // (`language/syntax.md`, Refinement).
        let variable = match self.state.force(&self.run, whole)? {
            Value::Local(local)
                if self.state.region.locals[local.0].value.is_none()
                    && record.telescope.is_some() =>
            {
                Some(local)
            }
            _ => None,
        };
        for field in 0..count {
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::Malformed.into());
            };
            let mark = self.next_binder(telescope)?.mark;
            let type_ = self.parameter(telescope)?;
            if of_proof && (into_data || expected.is_none()) && !self.is_proposition(type_)? {
                if into_data {
                    return Err(Wrong::Fault(crate::rules::count::FaultKind::DataOutOfProof).into());
                }
                sequence.owes = true;
            }
            let binding = match variable {
                Some(_) => {
                    let named = self.state.region.local(type_);
                    self.give_value(&mut sequence.names, named)?;
                    named
                }
                None => {
                    let projected = self.state.project(&self.run, whole, field as u32)?;
                    self.give_name(&mut sequence.names, type_, projected)?
                }
            };
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::Malformed.into());
            };
            self.give(telescope, binding)?;
            let name = bound(self, field, binding);
            self.named_in(sequence, name);
            match variable {
                // A name opened out of a variable is a piece of it.
                Some(_) => self.bound_out_of(binding, mark, (taken, field as u32), whole),
                None => self.bound(binding, mark, taken, field as u32),
            }
        }
        if let (Some(local), Some(telescope)) = (variable, &record.telescope) {
            let given = self.given(telescope);
            let built = match record.constructor {
                Some(constructor) => self.state.region.rigid(crate::rules::value::RigidNode {
                    mention: constructor.mention,
                    arguments: Some(given),
                }),
                None => self.state.region.tuple(given),
            };
            let before = self.state.region.refined();
            self.state.region.refine(local, built);
            sequence.opened.push(Opened::Refined(before));
        }
        Ok(())
    }

    /// The end of a sequence: its result, at the type expected of the
    /// sequence where one is, and then what the statements that took a
    /// value apart learned ends, and what the sequence owes is asked of
    /// its type. The node holds the statements and the result.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, `DataOutOfProof`, and the unknown the type
    /// waits on.
    pub fn sequence_ends(
        &mut self,
        node: Over<'s, R>,
        mut sequence: Sequence<R::Unknown>,
        mut result: Typed<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        // What the result holds that may not end is the sequence's.
        let holding = result.holding_taken();
        // The result is compared under what the statements learned, which
        // ends whatever the answer.
        let type_ = match sequence.expected {
            Some(expected) => self
                .part_at::<Refusal<R::Unknown>>(&result, expected)
                .map(|_| expected.type_()),
            None => self
                .take(&result)
                .map(|()| result.type_())
                .map_err(Refusal::from),
        };
        let mut closed = Ok(());
        for opened in sequence.opened.drain(..).rev() {
            match opened {
                Opened::Taking(taking) => self.take_ends(taking),
                Opened::Refined(before) => self.state.region.restore(before),
                Opened::Label(frame) => {
                    let ended = self.label_frame_ends(frame);
                    closed = closed.and(ended);
                }
            }
        }
        self.run.writing().stand_in(node, sequence.outside);
        let type_ = type_?;
        closed?;
        if sequence.owes {
            self.gives_a_proof(type_)?;
        }
        let result = self.here(&result);
        let Statements { statements, names } = sequence.written;
        let typed = self.typed(node, type_, holding, |builder| {
            match statements.is_empty() {
                true => result,
                false => builder.sequence(&statements, &names, result),
            }
        });
        Ok(typed)
    }

    /// What a sequence that opened a proof with a field of data owes,
    /// once its type is known: the type is a proposition (rule 4 of
    /// Rules).
    ///
    /// # Errors
    ///
    /// `DataOutOfProof`, and the unknown the type waits on.
    pub fn gives_a_proof(&mut self, type_: Value<R::Unknown>) -> Rule<'s, (), R> {
        if self.is_proposition(type_)? {
            Ok(())
        } else {
            Err(Wrong::Fault(crate::rules::count::FaultKind::DataOutOfProof).into())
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
    pub fn field_of(
        &mut self,
        value: Value<R::Unknown>,
        field: u32,
    ) -> Result<Value<R::Unknown>, Wrong> {
        self.state.project(&self.run, value, field)
    }

    /// The fields of a type, where it is a record.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub fn fields(&mut self, type_: Value<R::Unknown>) -> Result<Option<Fields>, Wrong> {
        Ok(self.record(type_)?.map(|record| Fields {
            count: record.fields() as usize,
            telescope: record.telescope,
            of_tuple: record.constructor.is_none(),
        }))
    }

    /// The rule of a function type: each binder's type is a type, under
    /// variables for the binders before it, and so is the result under
    /// them all. `binder` is given a position and the environment of the
    /// binders before it, and answers the type of the binder's type and
    /// the binder's type; `default` is given the same and the binder's
    /// type, and answers what the binder writes for a call that leaves it
    /// out, once a default it gives has that type; `bound` is told the
    /// variable made for a binder; `result` answers the type of the
    /// result, and the result.
    ///
    /// A default stands on a binder that does not run, or on any binder
    /// of an erased function, and a token takes `= _` alone
    /// (`language/syntax.md`, Defaults). `builds` says the binders are
    /// those of a constructor, the given number of them the binders of
    /// its former and the rest its fields: its type says nothing of a
    /// call, a default on a binder of the former is the former's, an
    /// erased callee, and a default on a field is judged by the class of
    /// the type it builds, an erased callee where that is `ghost`.
    ///
    /// The answer is the type of the function type, a sort, and its kind:
    /// the one `stated`, or, where none is, erased where the result is a
    /// type or is `ghost` with no binder declared of a type known to be
    /// used once, and one that runs otherwise
    /// (`language/theory.md`, Three kinds of function).
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown a type waits on, and what the parts refuse.
    #[expect(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "the parts of a function type, and the type with its kind"
    )]
    pub fn function_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
        binder: impl FnMut(&mut Self, usize, Environment) -> Result<BinderPart<R::Unknown>, E> + Send,
        default: impl FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        bound: impl FnMut(&mut Self, usize, Value<R::Unknown>),
        result: impl FnOnce(&mut Self, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<(Typed<R::Unknown>, Kinded<R::Unknown>), E> {
        self.function_type_levels(node, count, stated, builds, binder, default, bound, result)
            .map(|(typed, kind, _)| (typed, kind))
    }

    /// The rule of a function type, which answers too the level of the
    /// sort of each binder: the rule of a constructor reads those of its
    /// fields.
    #[expect(clippy::too_many_arguments, reason = "the parts of a function type")]
    pub(crate) fn function_type_levels<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
        mut binder: impl FnMut(&mut Self, usize, Environment) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        mut default: impl FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        mut bound: impl FnMut(&mut Self, usize, Value<R::Unknown>),
        result: impl FnOnce(&mut Self, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<FunctionTyped<R::Unknown>, E> {
        let environment = self.run.writing().environment(node);
        let mut binders = Vec::with_capacity(count);
        let mut defaults = Vec::new();
        let mut levels = Vec::with_capacity(count);
        let mut written = Vec::with_capacity(count);
        self.enter_erased();
        let ghost = stated == Some(Kind::Erased);
        // The binders of the declared type of a member in work are the
        // parameters the calls in it are read against.
        let of_signature = self.signature_of_caller();
        // A function written inside the declared type is not the body.
        let held = of_signature && self.hold_body();
        let mut bound = |check: &mut Self, position: usize, local: Value<R::Unknown>| {
            if of_signature {
                check.parameter_of_caller(local);
            }
            bound(check, position, local);
        };
        let typed = self
            .binders(
                node,
                environment,
                count,
                (ghost, builds.is_none()),
                &mut binder,
                &mut default,
                &mut bound,
                &mut binders,
                &mut defaults,
                &mut levels,
                &mut written,
            )
            .and_then(|inside| {
                let result = result(self, inside)?;
                self.take(&result).map_err(refusal)?;
                Ok(result)
            });
        self.leave();
        self.body_awaited_again(held);
        self.run.writing().stand_in(node, environment);
        let result = typed?;
        let result_level = self.is_sort(result.type_())?;
        let result_value = self.value(&result).map_err(refusal)?;
        let typed_binders = binders.clone();
        let kind = match stated {
            Some(kind) => Kinded::Is(kind),
            None => self.kind_of(binders, result_value)?,
        };
        // A function type with what is chosen at compile time has no
        // value in the program: a binder in the program that is no key,
        // and the result, hold none of it, at any depth
        // (`language/values.md`, What is chosen at compile time). A field
        // of a `type` may: a value of the `type` is then a key or held
        // `ghost`.
        if builds.is_none() && kind == Kinded::Is(Kind::Runs) {
            let parts = typed_binders
                .into_iter()
                .enumerate()
                .filter(|(position, _)| !written[*position].1.constant)
                .map(|(_, part)| part)
                .chain([(None, result_value)]);
            for (mark, type_) in parts {
                self.oblige(Obligation::Unchosen { mark, type_ })
                    .map_err(refusal)?;
            }
        }
        // Only a default asks whether the function runs.
        let runs = !defaults.is_empty() && self.kind_value(kind)? != Kind::Erased;
        for (position, mark, type_, given) in defaults {
            let owed = match builds {
                // A binder of the former, an erased callee.
                Some(former) if position < former => continue,
                Some(_) => Obligation::DefaultedField {
                    result: result_value,
                    mark,
                    type_,
                    given,
                },
                None if runs => Obligation::Defaulted { mark, type_, given },
                None => continue,
            };
            self.oblige(owed).map_err(refusal)?;
        }
        // A function type stands at the `max` of the levels of its parts.
        let mut parts = levels.clone();
        parts.push(result_level);
        let level = self.state.region.highest(&parts);
        let result = self.here(&result);
        let written_kind = <R::Writing as Writing>::kind(kind);
        let typed = self.typed(node, Value::Sort(None, level), None, |builder| {
            builder.function_type(written_kind, &written_binders(&written), result)
        });
        Ok((typed, kind, levels))
    }

    /// The rule of a tuple type: each field's type is a type, under
    /// variables for the fields before it. `binder`, `default` and `bound`
    /// are those of `function_type`.
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown a type waits on, and what `binder` refuses.
    pub fn tuple_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        mut binder: impl FnMut(&mut Self, usize, Environment) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        mut default: impl FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        mut bound: impl FnMut(&mut Self, usize, Value<R::Unknown>),
    ) -> Result<Typed<R::Unknown>, E> {
        let environment = self.run.writing().environment(node);
        let mut levels = Vec::with_capacity(count);
        let mut written = Vec::with_capacity(count);
        self.enter_erased();
        let typed = self.binders(
            node,
            environment,
            count,
            (false, false),
            &mut binder,
            &mut default,
            &mut bound,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut levels,
            &mut written,
        );
        self.leave();
        self.run.writing().stand_in(node, environment);
        typed?;
        // A tuple type stands at the `max` of the levels of its fields,
        // the lowest level for none.
        let level = self.state.region.highest(&levels);
        Ok(self.typed(node, Value::Sort(None, level), None, |builder| {
            builder.tuple_type(&written_binders(&written))
        }))
    }

    /// The binders of a function type or of a tuple type: each one's type
    /// is a type under variables for those before it, its mark is one
    /// the type can have, and its default, where it gives one, has its
    /// type. `defaults` holds the mark and the type of each binder that
    /// writes a default, and whether it gives one; `typed` the mark and
    /// the type of each; `written` each binder as its node writes it,
    /// with the variable the writer opened for it. Where they are the
    /// binders of a function stated erased, one that writes no mark is
    /// told where its type is known to be used once. Where `keys`, they
    /// are those of a function type, and one may be a key whose type
    /// names no binder before it that runs. The writer stands inside
    /// them all after.
    #[expect(clippy::too_many_arguments, reason = "the parts of a list of binders")]
    fn binders<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        environment: Environment,
        count: usize,
        (ghost, keys): (bool, bool),
        binder: &mut impl FnMut(&mut Self, usize, Environment) -> Result<BinderPart<R::Unknown>, E>,
        default: &mut impl FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        bound: &mut impl FnMut(&mut Self, usize, Value<R::Unknown>),
        typed: &mut Vec<(Option<Class>, Value<R::Unknown>)>,
        defaults: &mut Vec<Defaulted<R::Unknown>>,
        levels: &mut Vec<Found>,
        written: &mut Vec<(Option<Variable>, Binder)>,
    ) -> Result<Environment, E> {
        let frame = self.state.region.frame(environment, count);
        let start = self.state.region.frames[frame.0].start;
        let inside = |visible: usize| Environment::of(environment, frame, visible as u32);
        // The binders before that run, which the type of a key may not
        // name.
        let mut running = Vec::new();
        for position in 0..count {
            self.run.writing().stand_in(node, inside(position));
            let part = binder(self, position, inside(position))?;
            self.take(&part.type_).map_err(refusal)?;
            levels.push(self.is_sort(part.type_.type_())?);
            let type_ = self.value(&part.type_).map_err(refusal)?;
            let mark = part.mark;
            if part.constant && (!keys || self.names_any(type_, &running).map_err(refusal)?) {
                return Err(refusal(Wrong::KeyOutOfPlace));
            }
            match mark {
                Some(mark) => self.oblige(Obligation::Fits { mark, type_ }),
                None if ghost => self.oblige(Obligation::NotCounted { type_ }),
                None => Ok(()),
            }
            .map_err(refusal)?;
            typed.push((mark, type_));
            let asked = self.expected(type_);
            // A key is erased at the call, so it may write a default
            // (`language/values.md`, Keys).
            let given = match default(self, position, inside(position), asked)? {
                DefaultPart::Written => Default::Written,
                DefaultPart::Found => {
                    if !part.constant {
                        defaults.push((position, mark, type_, false));
                    }
                    Default::Found
                }
                DefaultPart::Given(given) => {
                    self.part_at::<E>(&given, asked)?;
                    if !part.constant {
                        defaults.push((position, mark, type_, true));
                    }
                    Default::Given(self.here(&given))
                }
            };
            let type_term = self.here(&part.type_);
            let local = self.state.region.local(type_);
            self.state.region.give(start + position as u32, local);
            if let Value::Local(local) = local
                && !part.constant
                && !self.chosen_at_compile_time(type_).map_err(refusal)?
                && matches!(
                    self.held(mark, type_, Held::Linear),
                    Ok(Held::Free | Held::Linear | Held::Tracked)
                )
            {
                running.push(local);
            }
            let variable = self.run.writing().bind(node);
            written.push((
                variable,
                Binder {
                    type_: type_term,
                    name: part.name,
                    mark,
                    constant: part.constant,
                    default: given,
                },
            ));
            bound(self, position, local);
        }
        self.run.writing().stand_in(node, inside(count));
        Ok(inside(count))
    }

    /// The rule of a function: the type expected is a function type of its
    /// kind and of `count` binders; each binder has the mark and the type
    /// of the binder of that type, under one variable for both; the body
    /// has the result type under them all. `binder` is given a position,
    /// the environment of the binders before it, the mark and the type
    /// expected and the variable, and answers the mark and the type of the binder;
    /// `body` is given the environment of the binders and the result type.
    ///
    /// Each binder holds its value as its mark and the class of its type
    /// say, and one that is used once is used exactly once on every path
    /// of the body, whose value is the result. An erased function counts
    /// nothing.
    ///
    /// # Errors
    ///
    /// `FunctionUnexpected`, `Kind`, `BinderCount`, `Mark`, `Mismatch`,
    /// the unknown a comparison waits on, and what the parts refuse.
    #[expect(clippy::too_many_arguments, reason = "the parts of a function")]
    pub fn function<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        stated: Option<Kind>,
        count: usize,
        mut binder: impl FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Binds<R::Unknown>, E>,
        entered: impl FnMut(&mut Self, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(&mut Self, Environment, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.function_over(
            node,
            expected,
            stated,
            count,
            &mut |check, position, inside, asked, (mark, constant)| match binder(
                check, position, inside, asked,
            )? {
                Binds::Stated { name } => {
                    let type_ = check
                        .stated(node, asked.type_(), Value::sort(None), |_| None)
                        .map_err(E::from)?;
                    Ok(Binder {
                        type_,
                        name,
                        mark,
                        constant,
                        default: Default::Written,
                    })
                }
                Binds::Written { part, default } => {
                    check.take(&part.type_).map_err(refusal)?;
                    check.is_sort(part.type_.type_())?;
                    let found = check.value(&part.type_).map_err(refusal)?;
                    let given = match default {
                        DefaultPart::Written => Default::Written,
                        DefaultPart::Found => Default::Found,
                        DefaultPart::Given(given) => {
                            let at = check.expected(found);
                            check.part_at::<E>(&given, at)?;
                            Default::Given(check.here(&given))
                        }
                    };
                    check.fits(found, asked.type_())?;
                    match check.marks_one(part.mark, mark, found).map_err(refusal)? {
                        Conversion::Equal => {}
                        Conversion::Different => return Err(refusal(Wrong::Mark)),
                        Conversion::Stuck(unknown) => return Err(Refusal::Stuck(unknown).into()),
                    }
                    Ok(Binder {
                        type_: check.here(&part.type_),
                        name: part.name,
                        mark,
                        constant: part.constant,
                        default: given,
                    })
                }
            },
            entered,
            body,
        )
    }

    /// The rule of a function against the function type its signature
    /// writes, which a rule typed: its binders are those of the type, read
    /// off the term the rule wrote. A function is of the kind of the type
    /// its signature writes.
    ///
    /// # Errors
    ///
    /// `Misplaced` where a name was bound in front since the type was
    /// written, and what the rule of a function refuses.
    pub fn function_of<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        type_: &Typed<R::Unknown>,
        count: usize,
        entered: impl FnMut(&mut Self, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(&mut Self, Environment, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        if type_.depth() != self.run.writing().depth() {
            return Err(refusal(Wrong::Misplaced));
        }
        let Form::FunctionType { binders, .. } = self.run.root().form(type_.term()) else {
            return Err(refusal(Wrong::Malformed));
        };
        let written: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let expected = self.value(type_).map_err(refusal)?;
        let expected = self.expected(expected);
        self.function_over(
            node,
            expected,
            None,
            count,
            &mut |_, position, _, _, (mark, _)| {
                let binder = *written
                    .get(position)
                    .ok_or(refusal::<_, E>(Wrong::BinderCount))?;
                if binder.mark != mark {
                    return Err(refusal(Wrong::Mark));
                }
                Ok(binder)
            },
            entered,
            body,
        )
    }

    /// The rule of a function, from what each binder writes on. Each
    /// binder holds its value as its mark and the class of its type say,
    /// and the function writes its node and states what it ran.
    #[expect(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "the parts of a function"
    )]
    fn function_over<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        stated: Option<Kind>,
        count: usize,
        binder: &mut dyn FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
            (Option<Class>, bool),
        ) -> Result<Binder, E>,
        mut entered: impl FnMut(&mut Self, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(&mut Self, Environment, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let environment = self.run.writing().environment(node);
        let mut telescope = self.telescope_or(expected.type_(), Wrong::FunctionUnexpected)?;
        // A function that states a kind is of the kind of its type. One
        // that states none takes it, and where it is not found yet the
        // body is walked as one that runs, the kind is logged as it
        // stands, and the replay reads it: the result the kind waits on
        // may be what the body gives.
        let kind = match (stated, telescope.kind) {
            (Some(stated), _) => {
                if self.telescope_kind(&telescope)? != stated {
                    return Err(refusal(Wrong::Kind));
                }
                Kinded::Is(stated)
            }
            (None, Some(kind)) => Kinded::Is(kind),
            (None, None) => {
                let closure = self.state.region.closures[telescope.closure.0];
                // The rule logs the kind as it stands: the replay reads
                // one that waits.
                match self.kind_read(closure) {
                    Ok(kind) => Kinded::Is(kind),
                    Err(Refusal::Stuck(unknown)) => Kinded::Waits(unknown),
                    Err(Refusal::Wrong(wrong)) => return Err(refusal(wrong)),
                }
            }
        };
        if (telescope.count - telescope.given) as usize != count {
            return Err(refusal(Wrong::BinderCount));
        }
        let frame = self.state.region.frame(environment, count);
        let start = self.state.region.frames[frame.0].start;
        let inside = |visible: usize| Environment::of(environment, frame, visible as u32);
        // A function with a key is the whole value of a definition, which
        // is compiled once for each value of its keys.
        let whole_value = self.at_value_of_definition();
        let called = self.called_through(telescope.closure).map_err(refusal)?;
        let of_caller = self.function_of_caller();
        let framed = match of_caller {
            Some(true) => crate::rules::count::Framed::Loop,
            _ => crate::rules::count::Framed::Function,
        };
        let begun = self.function_begins(kind, framed);
        if kind == Kinded::Is(Kind::Erased) {
            self.enter_erased();
        }
        let mut written = Vec::with_capacity(count);
        let walked = (|| {
            for position in 0..count {
                let expected = self.next_binder(&telescope).map_err(refusal)?;
                let mark = expected.mark;
                let asked = self.parameter(&telescope).map_err(refusal)?;
                let local = self.state.region.local(asked);
                self.give(&mut telescope, local).map_err(refusal)?;
                self.run.writing().stand_in(node, inside(position));
                self.enter_erased();
                let asked_at = self.expected(asked);
                let written_binder = binder(
                    self,
                    position,
                    inside(position),
                    asked_at,
                    (mark, expected.constant),
                );
                self.leave();
                let written_binder = written_binder?;
                // A constant a loop writes is a binder of its join point:
                // a write on a path the checker does not decide.
                if expected.constant && of_caller == Some(true) {
                    return Err(refusal(Wrong::Fault(
                        crate::rules::count::FaultKind::UndecidedPath,
                    )));
                }
                if written_binder.constant != expected.constant
                    || (expected.constant && !whole_value)
                {
                    return Err(refusal(Wrong::KeyOutOfPlace));
                }
                written.push((self.run.writing().bind(node), written_binder));
                self.state.region.give(start + position as u32, local);
                // A binder of a function the checker runs is a constant.
                let constant = expected.constant
                    || kind == Kinded::Is(Kind::Checked)
                    || (kind != Kinded::Is(Kind::Erased)
                        && self.chosen_at_compile_time(asked).map_err(refusal)?);
                if constant {
                    self.bound_constant(local);
                } else {
                    self.bound(local, mark, None, 0);
                }
                if of_caller.is_some() {
                    self.parameter_of_caller(local);
                }
                if let (true, Value::Local(local)) = (called.contains(&(position as u32)), local) {
                    self.state.region.locals[local.0].called_through = true;
                }
                entered(self, position, local, mark);
            }
            self.run.writing().stand_in(node, inside(count));
            let result = self.result(&telescope).map_err(refusal)?;
            let mark = self.positions_entered();
            self.enter_result(result);
            // The result of the function that is the value of a
            // definition holds what its value holds.
            if whole_value {
                self.hold_here(mark);
            }
            let asked = self.expected(result);
            let walked = body(self, inside(count), asked).and_then(|body| {
                self.part_at::<E>(&body, asked)?;
                Ok(body)
            });
            self.value_ends_path(result);
            self.leave();
            walked
        })();
        if kind == Kinded::Is(Kind::Erased) {
            self.leave();
        }
        self.run.writing().stand_in(node, environment);
        let ran = self.function_ends(kind, begun);
        let body = walked?;
        let body = self.here(&body);
        let written_kind = <R::Writing as Writing>::kind(kind);
        let typed = self.typed(node, expected.type_(), None, |builder| {
            builder.function(written_kind, &written_binders(&written), body)
        });
        self.function_ran(typed.term(), ran);
        Ok(typed)
    }

    /// The type of a term of the block in work, in an environment whose
    /// values are variables.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn infer(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let closed = self.run.root().free_range(term) == 0;
        let key = (
            term,
            if closed {
                Environment::EMPTY
            } else {
                environment
            },
        );
        // A term that is counted is walked where it stands: the type
        // found for it elsewhere says nothing of its uses here.
        if self.count.erased > 0
            && self.state.shortcuts.kept
            && let Some(type_) = self.state.region.types.get(key)
        {
            // Only a part that holds nothing is kept (below).
            return Ok(self.found(term, environment, type_, None));
        }
        let typed = self.nested(|check| check.infer_form(term, environment))?;
        // A part that holds what may not end says so where it is taken,
        // which a type found elsewhere would not.
        if typed.holding().is_none() {
            self.state.region.types.insert(key, typed.type_());
        }
        Ok(typed)
    }

    /// A term the driver read, of the type a rule found for it, and what
    /// it holds that may not end.
    fn found(
        &mut self,
        term: Term,
        environment: Environment,
        type_: Value<R::Unknown>,
        holding: Option<Box<crate::rules::holds::Holding>>,
    ) -> Typed<R::Unknown> {
        self.typed(Self::read_node(term, environment), type_, holding, |_| term)
    }

    /// Why the kernel's driver finds no type for a term of this form, but
    /// checks it against one: a function and a tuple, whose binders and
    /// fields a type gives. O(1).
    fn checked_only<U>(form: &Form<'_, U>) -> Option<Wrong> {
        match form {
            Form::Function { .. } => Some(Wrong::FunctionUnexpected),
            Form::Tuple { .. } => Some(Wrong::TupleUnexpected),
            _ => None,
        }
    }

    /// Whether the kernel's driver finds the type of a part (`infer`), or
    /// only checks it against one: a function and a tuple, and a sequence
    /// that takes a value apart (`take_statement`) or whose result is one
    /// of those. A driver that writes a part where the kernel's driver
    /// infers binds it with its type where it is not. A loop down the
    /// results of sequences: O(their statements).
    pub fn inferable(&self, part: &Typed<R::Unknown>) -> bool {
        self.inferable_term(part.term)
    }

    /// As `inferable`, of a term of the block in work.
    pub(crate) fn inferable_term(&self, mut term: Term) -> bool {
        loop {
            let form = self.run.root().form(term);
            if Self::checked_only(&form).is_some() {
                return false;
            }
            let Form::Sequence { statements, result } = form else {
                return true;
            };
            if statements
                .iter()
                .any(|statement| matches!(statement, SequenceStatement::Take { .. }))
            {
                return false;
            }
            term = result;
        }
    }

    fn infer_form(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let node = Self::read_node(term, environment);
        let form = self.run.root().form(term);
        if let Some(wrong) = Self::checked_only(&form) {
            return Err(wrong.into());
        }
        match form {
            Form::Projection { .. } => self.infer_projection(term, environment),
            Form::Field { .. } => self.infer_field(term, environment),
            Form::Cut { .. } => self.infer_cut(term, environment),
            Form::Mend { .. } => self.infer_mend(term, environment),
            Form::Cast { .. } => self.infer_cast(term, environment),
            Form::Ap { .. } => self.infer_ap(term, environment),
            Form::Decided { .. } => self.infer_decided(term, environment),
            Form::Variable(index) => self.infer_variable(term, index, environment),
            Form::Mention(target, _) => self.mention(node, target),
            Form::Sort(class, site) => self.sort(node, class, site.is_none()),
            // A finished term holds no unknown; one of the block in work
            // has the type whoever runs the rules gave it.
            Form::Unknown { unknown, .. } => {
                let type_ = self.run.unknown_type(unknown).ok_or(Wrong::Malformed)?;
                Ok(self.found(term, environment, type_, None))
            }
            // Refused above (`checked_only`).
            Form::Function { .. } | Form::Tuple { .. } => Err(Wrong::Malformed.into()),
            Form::TupleType { .. } => self.infer_tuple_type(term, environment),
            Form::Number { .. } | Form::List { .. } | Form::Offset { .. } => {
                self.infer_literal(term, environment)
            }
            Form::Array { .. } => self.infer_array(term, environment),
            Form::Sized { .. } => self.infer_sized(term, environment),
            Form::Sequence { .. } => self.infer_sequence(term, environment),
            Form::FunctionType { .. } => self.infer_function_type(term, environment, None),
            Form::Application { .. } => self.infer_application(term, environment),
            Form::Match { .. } => self.infer_match(term, environment),
        }
    }

    /// The type of a number or of a list of a finished term: the type it
    /// states, which its rule checks it against. Evaluation reads the
    /// type as it is written, so the term of the type of a `Natural`
    /// is the mention of the `type`, and that of a list the `type`
    /// applied.
    #[inline(never)]
    fn infer_literal(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let (stated, number, items) = match self.run.root().form(term) {
            Form::Number {
                type_,
                negative,
                magnitude,
            } => (type_, Some((negative, magnitude.to_vec())), Vec::new()),
            // More than a value: both are of the `Natural`.
            Form::Offset { type_, rest, .. } => (type_, Some((false, Vec::new())), vec![rest]),
            Form::List { type_, items } => (type_, None, items.iter().collect()),
            _ => return Err(Wrong::Malformed.into()),
        };
        self.enter_erased();
        let sort = self.infer(stated, environment).map(|typed| typed.type_());
        self.leave();
        self.is_sort(sort?)?;
        let type_ = self.evaluate(stated, environment)?;
        let root = self.state.root;
        let known = |check: &mut Self, term: Term| match check.run.root().form(term) {
            Form::Mention(target, _) => {
                let global = check.state.resolve(&check.run, root, target);
                check.known_name(global)
            }
            _ => None,
        };
        let function = match self.run.root().form(stated) {
            Form::Application { function, .. } => Some(function),
            _ => None,
        };
        let written = if known(self, stated) == Some(Known::Natural) {
            Written::Mention
        } else if function.is_some_and(|function| known(self, function) == Some(Known::List)) {
            Written::Applied
        } else {
            Written::Other
        };
        match number {
            Some((negative, magnitude)) => {
                let natural = self.numeric(type_)? == Numeric::Natural;
                if natural && written != Written::Mention {
                    return Err(Wrong::Malformed.into());
                }
                if let [rest] = items[..] {
                    if !natural {
                        return Err(Wrong::Malformed.into());
                    }
                    self.number_fits(type_, negative, &magnitude)?;
                    // The number holds what its rest holds, read at the
                    // whole number: the `.Successor`s it stands for write
                    // no fields to place it under, and a place nearer the
                    // root only refuses more.
                    let mut rest = self.check(rest, environment, type_)?;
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
                    return Err(Wrong::Malformed.into());
                }
                let expected = self.expected(type_);
                self.list(
                    Self::read_node(term, environment),
                    expected,
                    items.len(),
                    |check, position, expected| {
                        check.check(items[position], environment, expected.type_())
                    },
                )
            }
        }
    }

    /// The type of an array of a finished term: the type it states,
    /// whose cells are the type it states of them.
    #[inline(never)]
    fn infer_array(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Array {
            type_,
            cells,
            items,
            repeated,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let items: Vec<Term> = items.iter().collect();
        let mut stated = [type_, cells].map(|_| Value::sort(None));
        self.enter_erased();
        let walked = (|| {
            for (place, written) in [type_, cells].into_iter().enumerate() {
                let sort = self.infer(written, environment)?.type_();
                self.is_sort(sort)?;
                stated[place] = self.evaluate(written, environment)?;
            }
            Ok::<_, Refusal<R::Unknown>>(())
        })();
        self.leave();
        walked?;
        let expected = self.expected(stated[0]);
        self.array(
            Self::read_node(term, environment),
            expected,
            stated[1],
            items.len(),
            repeated,
            |check, position, expected| check.check(items[position], environment, expected.type_()),
        )
    }

    /// The type of a list of cells seen as an array, of a finished term.
    #[inline(never)]
    fn infer_sized(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Sized {
            type_,
            cells,
            length,
            statement,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        self.sized(
            Self::read_node(term, environment),
            |check| check.infer(type_, environment),
            |check| check.infer(statement, environment),
            |check| check.infer(cells, environment),
            |check, expected| check.check(length, environment, expected.type_()),
        )
    }

    /// The type of a tuple type of a finished term. Each form that holds
    /// parts stands apart from the walk of the forms, as this one does,
    /// so that the frame of that walk holds the locals of no form: the
    /// walk nests once for each level of a term, and a build that is not
    /// optimized gives every arm of a `match` its own place in the frame.
    #[inline(never)]
    fn infer_tuple_type(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::TupleType { binders } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        self.tuple_type(
            Self::read_node(term, environment),
            binders.len(),
            |check, position, inside| check.binder(binders[position], inside),
            |check, position, inside, asked| check.default(binders[position], inside, asked),
            |_, _, _| {},
        )
    }

    /// The type of a variable of a finished term.
    #[inline(never)]
    fn infer_variable(
        &mut self,
        term: Term,
        index: u32,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        match self.state.lookup(environment, index)? {
            Value::Local(local) => self.variable(Self::read_node(term, environment), local),
            _ => Err(Wrong::Malformed.into()),
        }
    }

    /// The rule of a variable: a local in scope, of the type of its
    /// binder, used where it stands. A run that writes writes the
    /// variable of the binder of the local (`Run::level_of`).
    ///
    /// # Errors
    ///
    /// `Malformed` where a run that writes has the local out of scope.
    pub fn variable(
        &mut self,
        node: Over<'s, R>,
        local: crate::rules::value::Local<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let level = self.run.level_of(local, None);
        if level.is_none() && <R::Writing as Writing>::existing(node).is_none() {
            return Err(Wrong::Malformed.into());
        }
        let type_ = self.mention_local(local);
        let level = level.unwrap_or_default();
        let holding = self.local_holding(local);
        let mut typed = self.typed(node, type_, holding, |builder| builder.at(level));
        typed.made.frame = self.holds_frame(type_)?;
        Ok(typed)
    }

    /// The type of a sequence of a finished term where none is expected.
    #[inline(never)]
    fn infer_sequence(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let (sequence, result) = self.statements(term, environment, None)?;
        let inside = sequence.inside();
        let result = self.infer(result, inside)?;
        self.sequence_ends(Self::read_node(term, environment), sequence, result)
    }

    /// The type of a field of a value of a finished term.
    #[inline(never)]
    fn infer_projection(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Projection { value, field } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let subject = self.subject();
        let value = self.infer(value, environment)?;
        self.projection(Self::read_node(term, environment), value, &subject, field)
    }

    /// The type of the address of a field of a finished term.
    #[inline(never)]
    fn infer_field(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Field { at, type_, field } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let at = self.infer(at, environment)?;
        self.field_address(Self::read_node(term, environment), at, field, |check| {
            check.infer(type_, environment)
        })
    }

    /// The type of a cut of a finished term.
    #[inline(never)]
    fn infer_cut(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Cut { access, pieces } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        self.cut(
            Self::read_node(term, environment),
            |check| check.infer(pieces, environment),
            |check| check.infer(access, environment),
        )
    }

    /// The type of a mend of a finished term.
    #[inline(never)]
    fn infer_mend(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Mend {
            type_,
            shell,
            pieces,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let pieces: Vec<Term> = pieces.iter().collect();
        self.mend(
            Self::read_node(term, environment),
            |check| check.infer(type_, environment),
            |check| check.infer(shell, environment),
            pieces.len(),
            |check, position| check.infer(pieces[position], environment),
        )
    }

    /// The type of a call of a finished term.
    #[inline(never)]
    fn infer_application(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Application {
            function,
            arguments,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let arguments: Vec<Term> = arguments.iter().collect();
        let subject = self.subject();
        let function = self.infer(function, environment)?;
        self.call(
            Self::read_node(term, environment),
            function,
            &subject,
            arguments.len(),
            |check, parameter| {
                check.check(
                    arguments[parameter.position],
                    environment,
                    parameter.expected.type_(),
                )
            },
        )
    }

    /// The type of a `match` of a finished term.
    #[inline(never)]
    fn infer_match(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Match {
            scrutinee,
            motive,
            branches,
            default,
            ..
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let own: Vec<u32> = branches.iter().map(|(number, _)| number).collect();
        let default = default.is_some();
        let motive = self.run.root().branch_form(motive);
        if motive.names.len() != 1 {
            return Err(Wrong::BinderCount.into());
        }
        let motive = motive.body;
        let subject = self.subject();
        let scrutinee = self.infer(scrutinee, environment)?;
        self.eliminate(
            Self::read_node(term, environment),
            scrutinee,
            &subject,
            &own,
            default,
            |check, inside, _| Ok(Motive::Family(check.infer(motive, inside)?)),
            |check, hypothesis| check.stated_hypothesis(term, None, &hypothesis),
            |check, offer| check.branch(term, None, &offer),
            |_, _| Wrong::MissingBranch.into(),
            |check, respects| check.stated_respects(term, &respects),
        )
    }

    /// The type of a `cast` of a finished term.
    #[inline(never)]
    fn infer_cast(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Cast {
            from,
            to,
            proof,
            value,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        self.cast(
            Self::read_node(term, environment),
            |check| check.infer(from, environment),
            |check| check.infer(to, environment),
            |check| check.infer(proof, environment),
            |check, asked| check.check(value, environment, asked.type_()),
        )
    }

    /// The type of a decided hole of a finished term.
    #[inline(never)]
    fn infer_decided(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Decided {
            goal,
            hypotheses,
            certificate,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let hypotheses: Vec<Term> = hypotheses.iter().collect();
        let certificate = certificate.to_vec();
        self.decided(
            Self::read_node(term, environment),
            |check| check.infer(goal, environment),
            hypotheses.len(),
            |check, place| check.infer(hypotheses[place], environment),
            &certificate,
        )
    }

    /// The type of an `ap` of a finished term, apart as `infer_cast` is.
    #[inline(never)]
    fn infer_ap(&mut self, term: Term, environment: Environment) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Ap {
            family,
            left,
            right,
            proof,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        self.ap(
            Self::read_node(term, environment),
            |check| check.infer(family, environment),
            |check, asked| check.check(left, environment, asked.type_()),
            |check, asked| check.check(right, environment, asked.type_()),
            |check| check.infer(proof, environment),
        )
    }

    /// The branch of an arm of a `match` of a finished term, or of the
    /// statement at a cursor of a sequence of one; none where the arm
    /// has no branch.
    fn branch_of(
        &self,
        term: Term,
        statement: Option<StatementCursor>,
        arm: Arm,
    ) -> Result<Option<luminus_terms::Branch>, Wrong> {
        let (branches, default) = match (self.run.root().form(term), statement) {
            (
                Form::Match {
                    branches, default, ..
                },
                None,
            ) => (branches, default),
            (Form::Sequence { statements, .. }, Some(cursor)) => match statements.read(cursor) {
                Some((
                    SequenceStatement::Take {
                        others, default, ..
                    },
                    _,
                )) => (others, default),
                _ => return Err(Wrong::Malformed),
            },
            _ => return Err(Wrong::Malformed),
        };
        Ok(match arm {
            Arm::Constructor(number) => branches.get(number),
            Arm::Default => default,
            Arm::Motive | Arm::Respects => None,
        })
    }

    /// A branch a rule offers, of a `match` of a finished term or of the
    /// statement at a cursor of a sequence of one: it binds the fields
    /// and the hypotheses offered, and its body has the type expected.
    fn branch(
        &mut self,
        term: Term,
        statement: Option<StatementCursor>,
        offer: &Offer<'_, R::Unknown>,
    ) -> Rule<'s, BranchPart<R::Unknown>, R> {
        let branch = self.branch_of(term, statement, offer.arm)?;
        let form = self
            .run
            .root()
            .branch_form(branch.ok_or(Wrong::MissingBranch)?);
        if form.names.len() != offer.fields.len() + offer.hypotheses.len()
            || form.hypotheses.len() != offer.hypotheses.len()
        {
            return Err(Wrong::FieldCount.into());
        }
        let body = form.body;
        Ok(BranchPart {
            names: Vec::new(),
            body: self.check(body, offer.inside, offer.expected.type_())?,
        })
    }

    /// What a `match` of a finished term on a class of a quotient holds
    /// of what the rule asks: its branch at a value, or the type of its
    /// proof that related values give one value.
    fn stated_respects(
        &mut self,
        term: Term,
        respects: &Respects<'_, R::Unknown>,
    ) -> Rule<'s, RespectsPart<R::Unknown>, R> {
        match *respects {
            Respects::Branch { field, environment } => {
                let branch = self.branch_of(term, None, Arm::Constructor(0))?;
                let branch = branch.ok_or(Wrong::MissingBranch)?;
                Ok(RespectsPart::Branch(self.branch_at(
                    branch,
                    environment,
                    &[field],
                )?))
            }
            Respects::Proof { inside, .. } => {
                let Form::Match {
                    respects: Some(proof),
                    ..
                } = self.run.root().form(term)
                else {
                    return Err(Wrong::Fault(crate::rules::count::FaultKind::QuotientRead).into());
                };
                let form = self.run.root().branch_form(proof);
                if form.names.len() != 3 || !form.hypotheses.is_empty() {
                    return Err(Wrong::BinderCount.into());
                }
                let body = form.body;
                Ok(RespectsPart::Proof(self.infer(body, inside)?))
            }
        }
    }

    /// The type a finished term states for a hypothesis a rule asks of:
    /// the branch of the arm states it, or, for the constructor a
    /// statement takes a value apart by, the statement.
    fn stated_hypothesis(
        &mut self,
        term: Term,
        statement: Option<StatementCursor>,
        hypothesis: &Hypothesis<'_, R::Unknown>,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let taken = match (self.run.root().form(term), statement) {
            (Form::Sequence { statements, .. }, Some(cursor)) => match statements.read(cursor) {
                Some((
                    SequenceStatement::Take {
                        constructor,
                        hypotheses,
                        ..
                    },
                    _,
                )) if hypothesis.arm == Arm::Constructor(constructor) => Some(hypotheses),
                _ => None,
            },
            _ => None,
        };
        let stated = match taken {
            Some(stated) => stated,
            None => {
                let branch = self.branch_of(term, statement, hypothesis.arm)?;
                self.run
                    .root()
                    .branch_form(branch.ok_or(Wrong::MissingBranch)?)
                    .hypotheses
            }
        };
        // A default branch that states no hypothesis has none.
        if hypothesis.arm == Arm::Default && stated.is_empty() {
            return Ok(None);
        }
        if hypothesis.position >= stated.len() {
            return Err(Wrong::FieldCount.into());
        }
        // The stated type is typed, and a type, before the rule compares
        // it with its equation: conversion skips a part of it that is a
        // proof, which no rule would read otherwise.
        let type_ = stated.get(hypothesis.position);
        let typed = self.infer(type_, hypothesis.inside)?;
        self.is_sort(typed.type_())?;
        Ok(Some(self.value(&typed)?))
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
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        self.infer_function_type_levels(term, environment, builds)
            .map(|(typed, _)| typed)
    }

    /// The rule of a function type over a finished term, with the level
    /// of the sort of each binder.
    pub(crate) fn infer_function_type_levels(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<'s, (Typed<R::Unknown>, Vec<Found>), R> {
        let Form::FunctionType {
            kind,
            binders,
            result,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        // A finished term states its kind.
        let Kinded::Is(kind) = kind else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let count = binders.len();
        let (typed, _, levels) = self.function_type_levels(
            Self::read_node(term, environment),
            count,
            Some(kind),
            builds,
            |check, position, inside| check.binder(binders[position], inside),
            |check, position, inside, asked| check.default(binders[position], inside, asked),
            |_, _, _| {},
            |check, inside| check.infer(result, inside),
        )?;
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
        expected: Option<Expected<R::Unknown>>,
    ) -> Rule<'s, (Sequence<R::Unknown>, Term), R> {
        let Form::Sequence { statements, result } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let (slots, mut cursor) = (statements.slots() as usize, statements.start());
        let mut sequence = self.sequence(Self::read_node(term, environment), expected, slots);
        loop {
            // The statement is read again from its place, so that nothing
            // of the term is held while a rule runs.
            let read: Option<(Statement, StatementCursor)> = match self.run.root().form(term) {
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
                            SequenceStatement::Take {
                                value,
                                type_,
                                constructor,
                                names,
                                others,
                                default,
                                ..
                            } => Statement::Take {
                                value,
                                type_,
                                constructor,
                                count: names.len(),
                                own: others.iter().map(|(number, _)| number).collect(),
                                default: default.is_some(),
                            },
                        };
                        (statement, next)
                    })
                }
                _ => None,
            };
            let Some((statement, next)) = read else {
                break;
            };
            self.state.step()?;
            match statement {
                Statement::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    let inside = sequence.inside();
                    let binding = self.bind_type(
                        Self::read_node(term, inside),
                        mark,
                        constant,
                        |check, inside| check.infer(type_, inside).map(Some),
                    )?;
                    let declared = binding.declared().ok_or(Wrong::Malformed)?;
                    let inside = sequence.inside();
                    let value = self.check(value, inside, declared)?;
                    self.bind_value(&mut sequence, binding, value, None)?;
                }
                Statement::Join {
                    type_,
                    value,
                    order,
                } => {
                    let inside = sequence.inside();
                    let binding = self.join_begins(
                        Self::read_node(term, inside),
                        &mut sequence,
                        None,
                        |check, inside| check.infer(type_, inside),
                    )?;
                    let inside = sequence.inside();
                    let value = self.check(value, inside, binding.type_())?;
                    self.join_ends(&mut sequence, binding, value, order.as_deref())?;
                }
                Statement::Label { type_, entry } => {
                    let inside = sequence.inside();
                    let binding = self.label_begins(
                        Self::read_node(term, inside),
                        &mut sequence,
                        None,
                        |check, inside| check.infer(type_, inside),
                    )?;
                    let inside = sequence.inside();
                    let entry = self.check(entry, inside, binding.expected().type_())?;
                    self.label_ends(&mut sequence, binding, entry, |_, _, _| None)?;
                }
                Statement::Open { value, count } => {
                    let inside = sequence.inside();
                    let subject = self.subject();
                    let value = self.infer(value, inside)?;
                    self.open_statement(&mut sequence, value, &subject, count, |_, _, _| None)?;
                }
                Statement::Take {
                    value,
                    type_,
                    constructor,
                    count,
                    own,
                    default,
                } => {
                    let inside = sequence.inside();
                    let subject = self.subject();
                    let value = self.infer(value, inside)?;
                    let mut fields = 0;
                    // A statement that failed left its branches open: the
                    // member is refused whole.
                    self.take_statement(
                        &mut sequence,
                        value,
                        &subject,
                        constructor,
                        &own,
                        default,
                        |check, inside, _| check.infer(type_, inside),
                        |_, _, _| {
                            fields += 1;
                            None
                        },
                        |check, hypothesis| {
                            check.stated_hypothesis(term, Some(cursor), &hypothesis)
                        },
                        |check, offer| check.branch(term, Some(cursor), &offer),
                        |_, _| Wrong::MissingBranch.into(),
                    )?;
                    if fields != count {
                        return Err(Wrong::FieldCount.into());
                    }
                }
            }
            cursor = next;
        }
        if sequence.names.given != sequence.names.slots {
            return Err(Wrong::Malformed.into());
        }
        Ok((sequence, result))
    }

    /// One binder of a function or of a function type of a finished term,
    /// typed in the environment of the binders before it.
    fn binder(
        &mut self,
        binder: Binder,
        inside: Environment,
    ) -> Rule<'s, BinderPart<R::Unknown>, R> {
        Ok(BinderPart {
            name: binder.name,
            mark: binder.mark,
            constant: binder.constant,
            type_: self.infer(binder.type_, inside)?,
        })
    }

    /// The default of a binder of a finished term, which has the type of
    /// the binder where it is given.
    fn default(
        &mut self,
        binder: Binder,
        inside: Environment,
        asked: Expected<R::Unknown>,
    ) -> Rule<'s, DefaultPart<R::Unknown>, R> {
        Ok(match binder.default {
            Default::Written => DefaultPart::Written,
            Default::Found => DefaultPart::Found,
            Default::Given(default) => {
                DefaultPart::Given(self.check(default, inside, asked.type_())?)
            }
        })
    }

    /// Refuses unless a term has a type, in an environment whose values
    /// are variables.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn check(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        match self.run.root().form(term) {
            Form::Function { .. } => {
                return self.nested(|check| check.check_function(term, environment, expected));
            }
            Form::Tuple { .. } => {
                return self.nested(|check| check.check_tuple(term, environment, expected));
            }
            Form::Sequence { .. } => {
                return self.nested(|check| check.check_sequence(term, environment, expected));
            }
            _ => {}
        }
        let found = self.infer(term, environment)?;
        // The part found, at the type expected, by the one rule of a part
        // found where a type is asked, which keeps the part whole.
        match self.checked(found, Expected(expected))? {
            Ok(typed) => Ok(typed),
            Err(_) => Err(Wrong::Mismatch.into()),
        }
    }

    /// A function of a finished term against the type expected of it,
    /// apart from `check` as the forms of `infer_form` are from it.
    #[inline(never)]
    fn check_function(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Function {
            kind,
            binders,
            body,
        } = self.run.root().form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let Kinded::Is(kind) = kind else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let count = binders.len();
        let expected = self.expected(expected);
        self.function(
            Self::read_node(term, environment),
            expected,
            Some(kind),
            count,
            |check, position, inside, _| {
                let part = check.binder(binders[position], inside)?;
                let asked = check.value(&part.type_)?;
                let asked = check.expected(asked);
                let default = check.default(binders[position], inside, asked)?;
                Ok(Binds::Written { part, default })
            },
            |_, _, _, _| {},
            |check, inside, asked| check.check(body, inside, asked.type_()),
        )
    }

    /// A tuple of a finished term against the type expected of it.
    #[inline(never)]
    fn check_tuple(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Tuple { fields } = self.run.root().form(term) else {
            return Err(Wrong::Malformed.into());
        };
        let fields: Vec<Term> = fields.iter().collect();
        let expected = self.expected(expected);
        self.tuple(
            Self::read_node(term, environment),
            expected,
            fields.len(),
            |check, parameter| {
                check.check(
                    fields[parameter.position],
                    environment,
                    parameter.expected.type_(),
                )
            },
        )
    }

    /// A sequence of a finished term against the type expected of it.
    #[inline(never)]
    fn check_sequence(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let asked = self.expected(expected);
        let (sequence, result) = self.statements(term, environment, Some(asked))?;
        let inside = sequence.inside();
        let checked = self.check(result, inside, expected);
        let result = match checked {
            Ok(result) => result,
            Err(refused) => {
                let mut sequence = sequence;
                for opened in sequence.opened.drain(..).rev() {
                    match opened {
                        Opened::Taking(taking) => self.take_ends(taking),
                        Opened::Refined(before) => self.state.region.restore(before),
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
        self.sequence_ends(Self::read_node(term, environment), sequence, result)
    }

    /// The value of a term of the block in work under one more value
    /// than an environment holds: a motive at a value.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn under(
        &mut self,
        term: Term,
        environment: Environment,
        value: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let frame = self.state.region.frame(environment, 1);
        let start = self.state.region.frames[frame.0].start;
        self.state.region.give(start, value);
        self.evaluate(term, Environment::of(environment, frame, 1))
    }
}

/// The statements of a sequence being written, with the binder of each
/// name they bind. Only the rules of a statement add to it.
#[derive(Default, Debug)]
pub struct Statements {
    pub(crate) statements: Vec<Bound>,
    pub(crate) names: Vec<(Variable, Option<Name>)>,
}

impl Statements {
    /// Whether no statement was written.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.statements.is_empty()
    }
}

/// What a call comes to: the type of its result, and its parts.
pub(crate) type Called<U> = (
    Value<U>,
    Vec<Typed<U>>,
    Vec<Option<Box<crate::rules::holds::Holding>>>,
);

/// The parts `fill` gives the binders of a telescope, and beside them
/// what each field of a value built holds that may not end.
type Filled<U> = (
    Vec<Typed<U>>,
    Vec<Option<Box<crate::rules::holds::Holding>>>,
);
