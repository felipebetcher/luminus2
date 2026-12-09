//! The rules of the statements of a sequence and of its end: `read_type`,
//! `bind_type` with `Binding::answer` and `Valued::bound`,
//! `open_statement` and `sequence_ends`. The sequence they fill is opened
//! by `sequence` (`scope.rs`).
//!
//! `open_statement` walks the telescope of the record a statement opens
//! once for all its fields, O(the fields).
//!
//! Time: O(1) for each name beside the typing of its value; O(the fields)
//! for a statement that opens a value.

use crate::kernel::layer::Typing;
use crate::kernel::scope::Names;
use crate::kernel::scope::Opened;
use crate::kernel::scope::ScopeForRules;
use crate::kernel::scope::Sequence;
use crate::kernel::scope::SequenceHeld;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Next;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::termination::holds::Holding;
use crate::kernel::termination::holds::HoldsForRules;
use crate::kernel::typed::TypedForRules;
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::typed::{Expected, Typed};
use crate::kernel::types::TypesForRules;
use crate::value::{Environment, Local, Value};
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::entries::Verdict;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::log::{Given, Obligation, Raised, Subject, SubjectKind};
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::Unknown;
use luminus_terms::{Class, Name};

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
    entry: luminus_rules_use_count::log::Entry,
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
    pub(crate) fn declared(&self) -> Option<Value> {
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
    /// The type declared, where the value is a part that writes locals
    /// bound outside it: it names them as the part leaves them
    /// (`language/values.md`, `loop`, After the loop), so the name is
    /// bound at `read`, the type the part gave its value read over them,
    /// written back where the statement stands. O(1).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the binding was made in an attempt given up.
    pub fn read_after<'s>(self, check: &mut Typing<'_, 's>, read: Expected) -> Rule<Self> {
        let mut binding = self.taken(&*check.work)?;
        if binding.declared.is_some() {
            binding.declared = Some(read);
            binding.written = None;
        }
        Ok(InAttempt::made(&*check.work, binding))
    }

    /// The value, walked in the position of the name: compared with the
    /// type the statement declares, before anything of it is taken.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and the unknown the comparison waits on.
    pub fn answer<'s>(self, check: &mut Typing<'_, 's>, value: Typed) -> Rule<Next<Valued>> {
        let valued = Valued {
            binding: self.taken(&*check.work)?,
            value,
        };
        let Some(declared) = valued.binding.declared else {
            return Ok(Next::Step(InAttempt::made(&*check.work, valued)));
        };
        let declared = check.asked_at(declared)?;
        if valued.value.type_() == declared {
            return Ok(Next::Step(InAttempt::made(&*check.work, valued)));
        }
        let compared = check.has_type_or_waits(valued.value.type_(), declared, |check| {
            check.value(&valued.value).map_err(Refusal::from)
        });
        match compared {
            Ok(Compared::Holds) => Ok(Next::Step(InAttempt::made(&*check.work, valued))),
            Ok(Compared::Waits(blocked, comparison)) => Ok(Next::Waits(Box::new(Waiting::new(
                valued, blocked, comparison,
            )))),
            Err(refusal) => Err(valued.refusing(check, refusal)),
        }
    }
}

impl Binding {
    /// The position of the name, left.
    fn left<'s>(&self, check: &mut Typing<'_, 's>, type_: Value) {
        match &self.untyped {
            None => check.count_kept_mut().leave(),
            Some((subject, counted)) => {
                check.count_kept_mut().leave_untyped(*counted);
                let mark = self.mark;
                check
                    .count_kept_mut()
                    .take_subject(subject, SubjectKind::Held { type_, mark });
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
    pub(crate) fn inside(&self) -> Environment {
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
        check: &mut Typing<'_, 's>,
        written: Option<Typed>,
    ) -> Rule<InAttempt<Binding>> {
        let DeclaringBinding { mark, constant, .. } = self.taken(&*check.work)?;
        let taken = match &written {
            Some(written) => check.take(written),
            None => Ok(()),
        };
        check.count_kept_mut().leave();
        taken?;
        let declared = match &written {
            Some(written) => {
                check.is_sort(written.type_())?;
                Some(check.value(written)?)
            }
            None => None,
        };
        let raised = check.counting().raised();
        let entry = check.count_kept().entry();
        let untyped = match (constant, declared) {
            (true, type_) => {
                let type_ = type_.unwrap_or(Value::sort(None));
                let entry = check
                    .counting()
                    .enter_constant(type_, luminus_rules_use_count::log::Computes::Always);
                let binding = Binding {
                    mark,
                    constant,
                    entry,
                    declared: declared.map(|declared| check.expected(declared)),
                    written,
                    raised,
                    untyped: None,
                };
                return Ok(InAttempt::made(&*check.work, binding));
            }
            (false, Some(type_)) => {
                check.counting().enter_held(type_, mark, Given::name())?;
                None
            }
            (false, None) => {
                // The value stands where its type says, once it is found.
                let subject = check.counting().subject();
                Some((subject, check.count_kept_mut().enter_untyped()))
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
        Ok(InAttempt::made(&*check.work, binding))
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
        check: &mut Typing<'_, 's>,
        sequence: &mut InAttempt<Sequence>,
        name: Option<Name>,
    ) -> Rule<Local> {
        let Valued { binding, mut value } = self.taken(&*check.work)?;
        let sequence = sequence.open(&*check.work)?;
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
            check
                .count_kept_mut()
                .constant_ends(binding.entry, computed, type_);
        }
        binding.left(check, type_);
        let (holding, bound) = taken?;
        if let Some(mark) = mark {
            check.counting().oblige(Obligation::Fits { mark, type_ })?;
        }
        // The calls of the value stay those of the block around: what
        // holds a new value gives one.
        let verdict = check.count_kept().verdict_since(binding.raised);
        let members = check.count_kept().undecided_since(binding.raised).to_vec();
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
    fn refusing<'s>(self, check: &mut Typing<'_, 's>, refusal: Refusal) -> Refusal {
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

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Rule<InAttempt<Self>> {
        Ok(InAttempt::made(&*check.work, self))
    }

    fn refused<'s>(self, check: &mut Typing<'_, 's>, refusal: Refusal) -> Rule<InAttempt<Self>> {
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
    pub fn answer<'s>(self, check: &mut Typing<'_, 's>, typed: Typed) -> Rule<Value> {
        let ReadingType { entered: () } = self.taken(&*check.work)?;
        let taken = check.take(&typed);
        check.count_kept_mut().leave();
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
    fn ended(self, check: &mut Typing<'_, 's>) -> Rule<Typed> {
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
        check: &mut Typing<'_, 's>,
        node: Fresh,
        sequence: &mut Sequence,
        held: &mut Vec<Holding>,
    ) -> Result<(), Wrong> {
        let mut closed = Ok(());
        for opened in sequence.opened.drain(..).rev() {
            match opened {
                Opened::Taking(taking) => held.extend(check.take_ends(taking).map(|held| *held)),
                Opened::Refined(before) => check.converting().refine_to(before),
                Opened::Label(frame) => {
                    let ended = check.label_frame_ends(frame);
                    closed = closed.and(ended);
                }
            }
        }
        check.writer.stand_in(node, sequence.outside);
        closed
    }

    /// A refused comparison of the result: what the statements opened
    /// ends, and the refusal is the answer.
    fn refusing(mut self, check: &mut Typing<'_, 's>, refusal: Refusal) -> Refusal {
        let _ = Self::closed(check, self.node, &mut self.sequence, &mut Vec::new());
        refusal
    }
}

impl GoesOn for SequenceEnds {
    type Step = Typed;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Rule<Typed> {
        self.ended(check)
    }

    fn refused<'s>(self, check: &mut Typing<'_, 's>, refusal: Refusal) -> Rule<Typed> {
        Err(self.refusing(check, refusal))
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for SequenceEnds {}

impl<'s> Typing<'_, 's> {
    /// The rule of a type a driver reads for its value alone, as
    /// `decide(P)` reads `P` (`language/values.md`, Deciding a
    /// proposition): walked in an erased position, so nothing of it runs,
    /// and taken there. Its term stands nowhere in the block: the driver
    /// writes what it finds from the value, and the rules check that.
    /// Its first step: the position is entered, and the driver walks the
    /// type there and answers it (`ReadingType::answer`).
    pub fn read_type(&mut self) -> InAttempt<ReadingType> {
        self.count_kept_mut().enter_type();
        InAttempt::made(&*self.work, ReadingType { entered: () })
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
        let inside = self.writer.environment(node);
        self.count_kept_mut().enter_type();
        let declaring = DeclaringBinding {
            inside,
            mark,
            constant,
            of: std::marker::PhantomData,
        };
        InAttempt::made(&*self.work, declaring)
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
        let sequence = sequence.open(&*self.work)?;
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
        self.counting().names_its_value(subject)?;
        let taken = self
            .count_kept_mut()
            .take_subject(subject, SubjectKind::Opened { type_: value_type });
        // A proof with a field that is no proposition is taken apart
        // only where a proof is expected (rule 4 of Rules): the type
        // expected of the sequence is then a proposition.
        // A type that waits on an unknown is asked when it is known.
        let expected = match sequence.expected() {
            Some(expected) if self.converting().waits_on(expected.type_())?.is_none() => {
                Some(expected.type_())
            }
            _ => None,
        };
        let of_proof = self.converting().is_proposition(value_type)?;
        let into_data = of_proof
            && match expected {
                Some(expected) => !self.converting().is_proposition(expected)?,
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
        let variable = if let Some(local) = self.converting().settled_forced(whole)?.head().local()
            && self.machine.region()[local].value().is_none()
            && record.telescope.is_some()
        {
            Some(local)
        } else {
            None
        };
        let mut bindings = Vec::with_capacity(count);
        let mut named = Vec::with_capacity(count);
        for (field, &name) in names.iter().enumerate() {
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::malformed().into());
            };
            let mark = self.converting().next_binder(telescope)?.mark;
            let type_ = self.converting().parameter(telescope)?;
            if of_proof
                && (into_data || expected.is_none())
                && !self.converting().is_proposition(type_)?
            {
                if into_data {
                    return Err(Wrong::Fault(
                        luminus_rules_block_in_work::run::FaultKind::DataOutOfProof,
                    )
                    .into());
                }
                sequence.owes = true;
            }
            let binding = match variable {
                Some(_) => {
                    let named = self.machine.values().local(type_);
                    self.give_value(&mut sequence.names, named)?;
                    named
                }
                None => {
                    let projected = self.machine.project(self.writer, whole, field as u32)?;
                    self.give_name(&mut sequence.names, type_, projected)?
                }
            };
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::malformed().into());
            };
            self.converting().give(telescope, binding)?;
            bindings.push(binding);
            named.push(self.named_in(sequence, name));
            match variable {
                // A name opened out of a variable is a piece of it.
                Some(_) => {
                    self.counting()
                        .bound_out_of(binding, mark, (taken, field as u32), whole)
                }
                None => self.counting().bound(binding, mark, taken, field as u32),
            }
        }
        if let Some(value) = written {
            sequence.push_written(luminus_terms::Bound::Open {
                value,
                names: named,
            });
        }
        if let (Some(local), Some(telescope)) = (variable, &record.telescope) {
            let given = self.converting().given(telescope);
            let built = match record.constructor {
                Some(constructor) => self.machine.member_at(
                    self.writer,
                    crate::value::RigidNode::new(constructor.mention(), Some(given)),
                )?,
                None => self.machine.values().tuple(given),
            };
            let before = self.machine.region().refined();
            self.converting().refine_local(local, built);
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
        let mut sequence = sequence.taken(&*self.work)?;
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
                match self.entries.verdicts.get(&unknown) {
                    Some((verdict, members)) => holds.join(*verdict, members),
                    None => holds.join(
                        Verdict::Undecided,
                        &[luminus_rules_block_in_work::entries::Leaned::Reserved(
                            unknown,
                        )],
                    ),
                }
            }
            self.count_kept_mut().gives(&holds);
            self.count_kept_mut().sequence_holds(false);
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
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait SequenceForRules<'s> {
    /// The name of a statement: a binding of the value, a binding that
    /// leans on members not decided yet, or a new value.
    fn name_value(
        &mut self,
        sequence: &mut Names,
        named: (Option<Class>, bool, luminus_rules_use_count::log::Entry),
        type_: Value,
        value: Value,
        verdict: Verdict,
        members: &[luminus_rules_block_in_work::entries::Leaned],
    ) -> Result<Local, Wrong>;
}

impl<'s> SequenceForRules<'s> for Typing<'_, 's> {
    fn name_value(
        &mut self,
        sequence: &mut Names,
        (mark, constant, entry): (Option<Class>, bool, luminus_rules_use_count::log::Entry),
        type_: Value,
        value: Value,
        verdict: Verdict,
        members: &[luminus_rules_block_in_work::entries::Leaned],
    ) -> Result<Local, Wrong> {
        let name = match verdict {
            Verdict::NoTerm => {
                let variable = self.machine.values().local(type_);
                self.give_value(sequence, variable)?;
                variable
            }
            Verdict::Term | Verdict::Undecided => self.give_name(sequence, type_, value)?,
        };
        if verdict == Verdict::Undecided {
            self.kept.memos_mut().lean(name, members);
        }
        if constant {
            self.counting().bound_constant(name);
        } else {
            self.counting().bound_to(name, mark, entry);
        }
        Ok(name)
    }
}
