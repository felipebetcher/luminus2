//! The join point (`language/values.md`, `loop`, The translation): a
//! function bound by a statement of a sequence, typed in the scope around
//! it, whose name is never a value. A `loop` is one called where it is
//! written, a function written in a body that calls itself is one called
//! by a function, and so is a row of a `match` that several leaves take.
//!
//! **A label** is a join point whose body is the rest of its own
//! sequence: the code after a part that jumps out of itself, which the
//! part calls at each end that does not jump. Its statement binds its
//! name, then its parameters as names of the sequence; its value is the
//! entry, the part, which is the value of the sequence from there. So
//! the code after such a part is the same sequence and nothing nests
//! however many there are, as a basic block is a label in a flat list
//! of instructions (Kennedy, "Compiling with continuations, continued",
//! ICFP 2007, binds such continuations by a flat `letcont`; recalled,
//! not read). Its type gives the type of the sequence, its body is
//! closed at the end of the sequence, and it never calls itself. The code
//! after each `match`, block or loop on the path to a call of a loop is
//! one, called at the ends of that part, so every call of a loop in code
//! that runs is a saturated call in tail position, as Maurer et al.
//! ask of a join point, and a jump of the backend.
//!
//! **Typing.** The statement writes a function type, and its function is
//! checked against it under the names before the statement and one more,
//! its own: the rule of Maurer, Downen, Ariola and Peyton Jones's
//! recursive join point ("Compiling without continuations", PLDI 2017,
//! JBIND and JREC), and the place Rocq's kernel types a local `fix`, in
//! its context with its lets (`kernel/inductive.ml`, `check_fix`). So the
//! function reads every local of its scope, the values of bindings and
//! what the branches around it learned included, with nothing closed
//! over. While its sequence is typed its name is a variable: a call of it
//! is compared as written, as a member is inside its open cycle.
//!
//! **The count.** The function is code of the one around it: it reads the
//! locals around it where it runs, but a value used once, which it is
//! given as an argument at each call (`log.rs`, `JoinCaptured`), and its
//! name stands only as the function of a call (`JoinNotCalled`). What a
//! call of it runs is what its function runs (`action.rs`), and nothing
//! through itself while its function is walked.
//!
//! **How it ends.** The statement states the positions of the binders
//! that each call of it inside its function goes down by, in
//! lexicographic order, or that it is `unbounded`. A call that does not
//! go down is a turn that waits where it gives, at a binder, a wait made
//! of that binder itself (`arguments.rs`, `Passed::Waited`): the call
//! spends an observation against the `Obligations` the loop carries,
//! which is a token, so the count sees it spent, and its signals read no
//! binder, so the loop named them at its entry (`language/concurrency.md`,
//! A turn that waits). That such turns are finitely many is no fact of
//! the core: it holds under a fair scheduler, which the model proves
//! (`model/`, the rule of waits); an observation stands only after an
//! atomic instruction (`luminus_rules`, `replay/region.rs`), so no erased
//! or tracked code makes one, and none of it turns without end. A call
//! that does not go down is a turn of a server loop where it gives, at a
//! binder of an `Effects`, what `progressed` gives of the trace that
//! binder has at the head of the turn (`arguments.rs`,
//! `Passed::Progressed`): the type of `progressed` says the turn did an
//! event `Observable` holds of, so its measure is the events left before
//! any N-th one, which no core term holds either; and the join point
//! carries the `Obligations` of its thread with nothing owed, as an
//! `unbounded` loop does, so the thread owes nothing at each call of its
//! name (`language/values.md`, How it ends, 4). A call is read where it
//! stands against the binders in scope (`termination.rs`), so a call of an
//! outer join point from an inner one is checked against the outer one's
//! binders: nested loops go down lexicographically by construction, and
//! no cycle crosses two join points.
//!
//! **Evaluation.** A sequence that is evaluated gives the name the head
//! `Head::Join`: the sequence, the names before the statement and the
//! statement's cursor. A call opens to the function under a frame of one
//! name holding that head, behind the guard a definition with a list has
//! (`luminus_values`, `opening.rs`, `measured`), and an `unbounded` one never opens. Two
//! heads of one statement of one term are one where what the term reads
//! of their scopes is (`luminus_rules_conversion`, `matches.rs`), so nothing holds a cycle and no
//! comparison unfolds without end.
//!
//! Time: the function once, and O(the list) at each call of it inside
//! it. Space: one name, and one entry for each such call until the
//! statement ends.

use crate::kernel::scope::ScopeForRules;
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::types::TypesForRules;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_terms::Unknown;
use luminus_terms::{JoinEnds, Kind, Kinded, Measure, Name};

use crate::kernel::layer::Typing;
use crate::kernel::scope::{Opened, Sequence, StatementAt};
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Next;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::termination::arguments::{goes_down, progresses, waits};
use crate::kernel::termination::bodies::AwaitedBody;
use crate::kernel::typed::Typed;
use crate::value::{Environment, Local, Origin, Value};
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_use_count::log::{Given, Raised};

/// The first half of a statement that binds a join point: its name, and
/// its type as written and as a value.
#[derive(Debug)]
#[must_use]
pub struct JoinBinding {
    local: Local,
    type_: crate::kernel::typed::Expected,
    /// Where the statement stands, before its own name.
    at: StatementAt,
    /// The term of its type, where the statement stands, and its name.
    written: Option<(luminus_terms::Term, (luminus_terms::Variable, Option<Name>))>,
}

impl JoinBinding {
    /// The type its function is checked against.
    pub(crate) fn type_(&self) -> Value {
        self.type_.type_()
    }

    /// The type its function is asked at, which the rule found a type.
    pub fn expected(&self) -> crate::kernel::typed::Expected {
        self.type_
    }

    /// Its name, in scope in its function and after the statement.
    pub fn name(&self) -> Local {
        self.local
    }
}

/// The first half of a statement that binds a label: its name, its type,
/// where it stands, and the type of its sequence, which its entry and
/// its body give.
#[derive(Debug)]
#[must_use]
pub struct LabelBinding {
    local: Local,
    type_: Value,
    parameters: u32,
    at: StatementAt,
    /// The term of its type, where the statement stands, and its name.
    written: Option<(luminus_terms::Term, (luminus_terms::Variable, Option<Name>))>,
    result: crate::kernel::typed::Expected,
    /// The calls raised where the label began: what its entry raises
    /// since is the sequence's (`LabelEntry::ends`).
    raised: Raised,
}

impl LabelBinding {
    /// The type its entry is walked against: that of its sequence.
    pub(crate) fn expected(&self) -> crate::kernel::typed::Expected {
        self.result
    }

    /// Its name, in scope in its entry and after the statement.
    pub fn name(&self) -> Local {
        self.local
    }
}

/// What a label leaves open to the end of its sequence: the frame of the
/// rest of it, its body.
#[derive(Debug)]
pub(crate) struct LabelFrame {
    kind: Kind,
}

/// The first step of a statement that binds a join point: the position
/// of its type is entered, and the driver walks the type there.
#[must_use]
pub struct DeclaringJoin {
    inside: Environment,
    name: Option<Name>,
    of: std::marker::PhantomData<Unknown>,
}

/// The first step of a statement that binds a label: the position of its
/// type is entered, and the driver walks the type there.
#[must_use]
pub struct DeclaringLabel {
    inside: Environment,
    name: Option<Name>,
    /// The type of its sequence.
    result: Value,
    /// The calls raised where it began.
    raised: Raised,
}

/// The type of a join point or of a label, walked in the position its
/// first step entered: taken there, and its value, which is a type.
fn declared_taken<'s>(check: &mut Typing<'_, 's>, written: &Typed) -> Result<Value, Refusal> {
    let taken = check.take(written);
    check.count_kept_mut().leave();
    taken?;
    check.is_sort(written.type_())?;
    Ok(check.value(written)?)
}

impl DeclaringJoin {
    /// The environment the type is walked in.
    #[must_use]
    pub(crate) fn inside(&self) -> Environment {
        self.inside
    }
}

impl InAttempt<DeclaringJoin> {
    /// The type of a join point, walked: its name is bound from here on,
    /// its own function included, which the driver walks next against
    /// the type (`JoinBinding::function`), giving its rule the body the
    /// answer holds (`Check::function`). The writer stands inside the
    /// name.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`.
    pub fn answer<'s>(
        self,
        check: &mut Typing<'_, 's>,
        sequence: &mut InAttempt<Sequence>,
        written: Typed,
    ) -> Result<(InAttempt<JoinBinding>, AwaitedBody), Refusal> {
        let declaring = self.taken(&*check.work)?;
        let sequence = sequence.open(&*check.work)?;
        let type_ = declared_taken(check, &written)?;
        let entry = check.count_kept().entry();
        check.room_in(&mut sequence.names, 1);
        let name_value = check.machine.values().local(type_);
        check.give_value(&mut sequence.names, name_value)?;
        check.counting().bound_to(name_value, None, entry);
        let local = name_value;
        check
            .machine
            .values()
            .set_origin(local, Origin::Join { function: None });
        // The statement stands before its own name.
        let at = sequence.next_at();
        let written = match sequence.writes {
            true => Some(check.statement_part(at, 0, &written)?),
            false => None,
        };
        let name = check.named_in(sequence, declaring.name);
        let written = written.map(|written| (written, name));
        let body = check.kept.bodies_mut().join_body_begins(local);
        check.counting().enter_held(type_, None, Given::name())?;
        let binding = JoinBinding {
            local,
            type_: check.expected(type_),
            at,
            written,
        };
        Ok((InAttempt::made(&*check.work, binding), body))
    }
}

impl DeclaringLabel {
    /// The environment the type is walked in.
    #[must_use]
    pub(crate) fn inside(&self) -> Environment {
        self.inside
    }
}

impl InAttempt<DeclaringLabel> {
    /// The type of a label, walked: a function type whose calls each
    /// give the type of the sequence, which is compared before anything
    /// is bound (`LabelTyped::bound`).
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, `Mismatch` where the type gives another,
    /// and the unknown the comparison waits on.
    pub fn answer<'s>(
        self,
        check: &mut Typing<'_, 's>,
        written: Typed,
    ) -> Result<Next<LabelTyped>, Refusal> {
        let declaring = self.taken(&*check.work)?;
        let result = declaring.result;
        let type_ = declared_taken(check, &written)?;
        // Each call of it gives the value of the sequence.
        let mut telescope = check.converting().telescope(type_)?;
        let parameters = telescope.count() - telescope.given();
        for _ in 0..parameters {
            let parameter = check.converting().parameter(&telescope)?;
            let variable = check.machine.values().local(parameter);
            check.converting().give(&mut telescope, variable)?;
        }
        let gives = check.converting().result(&telescope)?;
        let typed = LabelTyped {
            name: declaring.name,
            type_,
            parameters,
            written,
            result,
            raised: declaring.raised,
        };
        match check.fit_or_waits(gives, result)? {
            Compared::Holds => Ok(Next::Step(InAttempt::made(&*check.work, typed))),
            Compared::Waits(blocked, comparison) => Ok(Next::Waits(Box::new(Waiting::new(
                typed, blocked, comparison,
            )))),
        }
    }
}

/// A join point whose function was compared with its type, and not taken
/// yet.
#[must_use]
pub struct JoinFunction {
    binding: JoinBinding,
    function: Typed,
}

impl InAttempt<JoinBinding> {
    /// The function, walked against the type: compared with it before
    /// anything of it is taken.
    ///
    /// # Errors
    ///
    /// `Mismatch`, and the unknown the comparison waits on.
    pub fn function<'s>(
        self,
        check: &mut Typing<'_, 's>,
        function: Typed,
    ) -> Result<Next<JoinFunction>, Refusal> {
        let binding = self.taken(&*check.work)?;
        let type_ = check.asked_at(binding.type_)?;
        let walked = JoinFunction { binding, function };
        if walked.function.type_() == type_ {
            return Ok(Next::Step(InAttempt::made(&*check.work, walked)));
        }
        let compared = check.has_type_or_waits(walked.function.type_(), type_, |check| {
            check.value(&walked.function).map_err(Refusal::from)
        });
        match compared {
            Ok(Compared::Holds) => Ok(Next::Step(InAttempt::made(&*check.work, walked))),
            Ok(Compared::Waits(blocked, comparison)) => Ok(Next::Waits(Box::new(Waiting::new(
                walked, blocked, comparison,
            )))),
            Err(refusal) => Err(walked.refusing(check, refusal)),
        }
    }
}

impl InAttempt<JoinFunction> {
    /// The function, taken, and the statement ends: each call of the join
    /// point inside it goes down by `order`, the positions of its
    /// binders, or it is `unbounded` where `order` is none. The answer
    /// is the name.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Recursion`.
    pub fn ends<'s>(
        self,
        check: &mut Typing<'_, 's>,
        sequence: &mut InAttempt<Sequence>,
        order: Option<&[u32]>,
    ) -> Result<Value, Refusal> {
        let JoinFunction { binding, function } = self.taken(&*check.work)?;
        let sequence = sequence.open(&*check.work)?;
        let taken = check.take(&function);
        check.count_kept_mut().join_function_ends(binding.local);
        check.count_kept_mut().leave();
        let calls = check.join_body_calls(true)?;
        taken?;
        // A loop that may not end makes the definition around it one, and
        // carries the `Obligations` of its thread with nothing owed, which
        // its entry and each call of its name take.
        if order.is_none() {
            check.may_not_end();
            if !check.carries_obligations(binding.type_())? {
                check.count_kept_mut().unbounded_owes();
            }
        }
        // Each call goes down by the list, is a turn that waits, as it
        // gives, at a binder, a wait made of that binder itself
        // (`arguments.rs`, `Passed::Waited`; `language/concurrency.md`,
        // A turn that waits), or is a turn of a server loop, whose thread
        // owes nothing at each call (`Passed::Progressed`;
        // `language/values.md`, How it ends, 4).
        if let Some(order) = order {
            let measures: Vec<Measure> = order.iter().map(|&at| Measure::Parameter(at)).collect();
            if calls.iter().any(|passed| {
                !goes_down(&measures, &measures, passed) && !waits(passed) && !progresses(passed)
            }) {
                return Err(Wrong::Recursion.into());
            }
            if calls.iter().any(|passed| progresses(passed))
                && !check.carries_obligations(binding.type_())?
            {
                return Err(Wrong::Recursion.into());
            }
        }
        // The function stands under the statement's own name.
        let value = check.statement_part(binding.at, 1, &function)?;
        check.machine.values().set_origin(
            binding.local,
            Origin::Join {
                function: Some(value),
            },
        );
        if let Some((type_, name)) = binding.written {
            sequence.push_written(luminus_terms::Bound::Join {
                name,
                type_,
                value,
                ends: order.map_or(JoinEnds::Unbounded, |order| JoinEnds::Order(order.to_vec())),
            });
        }
        Ok(Value::local(binding.local))
    }
}

impl Typing<'_, '_> {
    /// Whether a function type has a binder of the known `Obligations` at
    /// the empty list of the known `List`: what an `unbounded` loop and a
    /// server loop carry. O(the binders).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn carries_obligations(&mut self, type_: Value) -> Result<bool, Refusal> {
        let mut telescope = self.converting().telescope(type_)?;
        while telescope.given() < telescope.count() {
            let binder = self.converting().parameter(&telescope)?;
            if let Some((luminus_terms::Known::Obligations { .. }, given)) =
                self.converting().known_applied(binder)?
                && let [_, owed] = given[..]
                && self.converting().is_empty_list(owed)?
            {
                return Ok(true);
            }
            self.converting().bind(&mut telescope)?;
        }
        Ok(false)
    }
}

impl JoinFunction {
    /// A refused comparison: the body of the join point ends, and the
    /// refusal is the answer.
    fn refusing<'s>(self, check: &mut Typing<'_, 's>, refusal: Refusal) -> Refusal {
        check
            .count_kept_mut()
            .join_function_ends(self.binding.local);
        check.count_kept_mut().leave();
        match check.join_body_calls(true) {
            Ok(_) => refusal,
            Err(wrong) => wrong.into(),
        }
    }
}

impl GoesOn for JoinFunction {
    type Step = InAttempt<Self>;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Result<InAttempt<Self>, Refusal> {
        Ok(InAttempt::made(&*check.work, self))
    }

    fn refused<'s>(
        self,
        check: &mut Typing<'_, 's>,
        refusal: Refusal,
    ) -> Result<InAttempt<Self>, Refusal> {
        Err(self.refusing(check, refusal))
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for JoinFunction {}

/// A label whose type was found to give the type of its sequence: what
/// is left is to bind its name in the sequence.
#[must_use]
pub struct LabelTyped {
    name: Option<Name>,
    type_: Value,
    parameters: u32,
    written: Typed,
    result: Value,
    raised: Raised,
}

impl InAttempt<LabelTyped> {
    /// The name of the label, bound from here on, the entry included,
    /// which the driver walks next against the type of the sequence
    /// (`LabelBinding::entry`). The writer stands inside the name.
    ///
    /// # Errors
    ///
    /// `Misplaced`.
    pub fn bound<'s>(
        self,
        check: &mut Typing<'_, 's>,
        sequence: &mut InAttempt<Sequence>,
    ) -> Result<InAttempt<LabelBinding>, Refusal> {
        let LabelTyped {
            name,
            type_,
            parameters,
            written,
            result,
            raised,
        } = self.taken(&*check.work)?;
        let sequence = sequence.open(&*check.work)?;
        let entry = check.count_kept().entry();
        check.room_in(&mut sequence.names, 1 + parameters as usize);
        let name_value = check.machine.values().local(type_);
        check.give_value(&mut sequence.names, name_value)?;
        check.counting().bound_to(name_value, None, entry);
        let local = name_value;
        check
            .machine
            .values()
            .set_origin(local, Origin::Join { function: None });
        check.kept.bodies_mut().label_entry_begins(local);
        let at = sequence.next_at();
        let written = match sequence.writes {
            true => Some(check.statement_part(at, 0, &written)?),
            false => None,
        };
        let name = check.named_in(sequence, name);
        let written = written.map(|written| (written, name));
        let binding = LabelBinding {
            local,
            type_,
            parameters,
            at,
            written,
            result: check.expected(result),
            raised,
        };
        Ok(InAttempt::made(&*check.work, binding))
    }
}

impl GoesOn for LabelTyped {
    type Step = InAttempt<Self>;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Result<InAttempt<Self>, Refusal> {
        Ok(InAttempt::made(&*check.work, self))
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for LabelTyped {}

/// A label whose entry was compared with the type of its sequence, and
/// not taken yet.
#[must_use]
pub struct LabelEntry {
    binding: LabelBinding,
    entry: Typed,
}

impl InAttempt<LabelBinding> {
    /// The entry, walked against the type of the sequence: compared with
    /// it before anything of it is taken.
    ///
    /// # Errors
    ///
    /// `Mismatch`, and the unknown the comparison waits on.
    pub fn entry<'s>(
        self,
        check: &mut Typing<'_, 's>,
        entry: Typed,
    ) -> Result<Next<LabelEntry>, Refusal> {
        let binding = self.taken(&*check.work)?;
        let result = check.asked_at(binding.result)?;
        let walked = LabelEntry { binding, entry };
        if walked.entry.type_() == result {
            return Ok(Next::Step(InAttempt::made(&*check.work, walked)));
        }
        let compared = check.has_type_or_waits(walked.entry.type_(), result, |check| {
            check.value(&walked.entry).map_err(Refusal::from)
        })?;
        match compared {
            Compared::Holds => Ok(Next::Step(InAttempt::made(&*check.work, walked))),
            Compared::Waits(blocked, comparison) => Ok(Next::Waits(Box::new(Waiting::new(
                walked, blocked, comparison,
            )))),
        }
    }
}

impl LabelEntry {
    /// How many parameters the label has.
    #[must_use]
    pub(crate) fn parameters(&self) -> usize {
        self.binding.parameters as usize
    }
}

impl InAttempt<LabelEntry> {
    /// The entry, taken: the parameters are bound, each named as `names`
    /// says at its position, and the rest of the sequence is the label's
    /// body: code of the function around it, as a join point's function
    /// is, that reads no value used once from before the label
    /// (`JoinCaptured`) and never calls the label (`Recursion`), which
    /// `sequence_ends` closes. The answer is the parameters.
    ///
    /// # Errors
    ///
    /// `Misplaced`, and `Malformed` where `names` is not one name for
    /// each parameter.
    pub fn ends<'s>(
        self,
        check: &mut Typing<'_, 's>,
        sequence: &mut InAttempt<Sequence>,
        names: &[Option<Name>],
    ) -> Result<Vec<Local>, Refusal> {
        let LabelEntry { binding, entry } = self.taken(&*check.work)?;
        let sequence = sequence.open(&*check.work)?;
        if names.len() != binding.parameters as usize {
            return Err(Wrong::malformed().into());
        }
        check.take(&entry)?;
        let mut telescope = check.converting().telescope(binding.type_)?;
        let kind = check.converting().telescope_kind(&telescope)?;
        // Its entry stands under its own name; the statement is written
        // once its parameters are bound.
        let written = match binding.written {
            Some((type_, name)) => {
                Some((type_, name, check.statement_part(binding.at, 1, &entry)?))
            }
            None => None,
        };
        // The rest of the sequence is the body of the label.
        let body = check.kept.bodies_mut().join_body_begins(binding.local);
        check.kept.bodies_mut().function_of_caller(body)?;
        // What the rest runs is what the sequence runs: the mark of its
        // beginning is not read at its end (`Check::rest_ends`).
        let _ = check.counting().function_begins(
            Kinded::Is(kind),
            luminus_rules_use_count::log::Framed::Label,
            None,
        );
        if kind == Kind::Erased {
            check.count_kept_mut().enter_erased();
        }
        let mut bound = Vec::with_capacity(names.len());
        let mut parameters = Vec::with_capacity(names.len());
        for &name in names {
            let mark = check.converting().next_binder(&telescope)?.mark;
            let type_ = check.converting().parameter(&telescope)?;
            let parameter = check.machine.values().local(type_);
            bound.push(parameter);
            check.converting().give(&mut telescope, parameter)?;
            check.give_value(&mut sequence.names, parameter)?;
            check.counting().bound(parameter, mark, None, 0);
            check.kept.bodies_mut().parameter_of_caller(parameter);
            parameters.push(check.named_in(sequence, name));
        }
        if let Some((type_, name, value)) = written {
            sequence.push_written(luminus_terms::Bound::Join {
                name,
                type_,
                value,
                ends: JoinEnds::Rest(parameters),
            });
        }
        check.kept.bodies_mut().label_entered(&bound);
        check.count_kept_mut().enter_result(binding.result.type_());
        sequence.opened.push(Opened::Label(LabelFrame { kind }));
        // What the entry raised gives the value of the sequence from here,
        // and not the statement in work, which takes the label's
        // parameter.
        check.held_by_sequence(sequence, binding.raised)?;
        Ok(bound)
    }
}

impl GoesOn for LabelEntry {
    type Step = InAttempt<Self>;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Result<InAttempt<Self>, Refusal> {
        Ok(InAttempt::made(&*check.work, self))
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for LabelEntry {}

impl<'s> Typing<'_, 's> {
    /// The rule of a statement that binds a join point: its type is a
    /// type, its name is bound from here on, its own function included,
    /// and the function is then walked against the type. Its steps: the
    /// type, walked in the position this enters (`DeclaringJoin::answer`);
    /// the function, compared with the type (`JoinBinding::function`);
    /// then the statement ends (`JoinFunction::ends`).
    pub fn join_begins(&mut self, node: Fresh, name: Option<Name>) -> InAttempt<DeclaringJoin> {
        let inside = self.writer.environment(node);
        self.count_kept_mut().enter_type();
        let declaring = DeclaringJoin {
            inside,
            name,
            of: std::marker::PhantomData,
        };
        InAttempt::made(&*self.work, declaring)
    }

    /// What each argument of each call of the join point in work is, of
    /// its binders: what its list is found from.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn join_calls(
        &mut self,
    ) -> Result<Vec<Box<[crate::kernel::termination::arguments::Passed]>>, Wrong> {
        self.join_body_calls(false)
    }

    /// The rule of a statement that binds a label: a join point whose
    /// body is the rest of its sequence, from the next statement on, and
    /// whose entry, the code that runs where it stands, is the value of
    /// the sequence from here. Its type is a function type to the type of
    /// the sequence; its name is bound from here on, the entry included.
    /// Its steps: the type, walked in the position this enters
    /// (`DeclaringLabel::answer`), which may wait on the comparison of what
    /// it gives; the name bound (`LabelTyped::bound`); the entry, walked
    /// against the type of the sequence and compared with it
    /// (`LabelBinding::entry`); then the parameters bound and the rest of
    /// the sequence opened as its body (`LabelEntry::ends`).
    ///
    /// So the code after a part that jumps is one more statement of the
    /// same sequence, and nothing nests for the number of such parts.
    ///
    /// # Errors
    ///
    /// `SequenceUnexpected` where the sequence has no type yet.
    pub fn label_begins(
        &mut self,
        node: Fresh,
        sequence: &InAttempt<Sequence>,
        name: Option<Name>,
    ) -> Result<InAttempt<DeclaringLabel>, Refusal> {
        self.work.alive(sequence.attempt())?;
        let expected = sequence.expected().ok_or(Wrong::SequenceUnexpected)?;
        let result = self.asked_at(expected)?;
        let inside = self.writer.environment(node);
        self.count_kept_mut().enter_type();
        let raised = self.counting().raised();
        let declaring = DeclaringLabel {
            inside,
            name,
            result,
            raised,
        };
        Ok(InAttempt::made(&*self.work, declaring))
    }

    /// The end of the rest of a sequence a label opened, where its
    /// sequence ends: the body of the label ends, and it calls no label.
    pub(crate) fn label_frame_ends(&mut self, frame: LabelFrame) -> Result<(), Wrong> {
        self.count_kept_mut().leave();
        if frame.kind == Kind::Erased {
            self.count_kept_mut().leave();
        }
        self.count_kept_mut().rest_ends();
        if !self.join_body_calls(true)?.is_empty() {
            return Err(Wrong::Recursion);
        }
        Ok(())
    }
}
