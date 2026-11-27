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
//! given as an argument at each call (`count.rs`, `JoinCaptured`), and its
//! name stands only as the function of a call (`JoinNotCalled`). What a
//! call of it runs is what its function runs (`action.rs`), and nothing
//! through itself while its function is walked.
//!
//! **How it ends.** The statement states the positions of the binders
//! that each call of it inside its function goes down by, in
//! lexicographic order, or that it is `unbounded`. A call is read where it
//! stands against the binders in scope (`termination.rs`), so a call of an
//! outer join point from an inner one is checked against the outer one's
//! binders: nested loops go down lexicographically by construction, and
//! no cycle crosses two join points.
//!
//! **Evaluation.** A sequence that is evaluated gives the name the head
//! `Head::Join`: the sequence, the names before the statement and the
//! statement's cursor. A call opens to the function under a frame of one
//! name holding that head, behind the guard a definition with a list has
//! (`evaluate.rs`, `measured`), and an `unbounded` one never opens. Two
//! heads of one statement of one term are one where what the term reads
//! of their scopes is (`convert.rs`), so nothing holds a cycle and no
//! comparison unfolds without end.
//!
//! Time: the function once, and O(the list) at each call of it inside
//! it. Space: one name, and one entry for each such call until the
//! statement ends.

use luminus_terms::{JoinEnds, Kind, Kinded, Measure, Name};

use crate::rules::action::FunctionMark;
use crate::rules::check::Check;
use crate::rules::count::Given;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::termination::goes_down;
use crate::rules::typed::{Over, Typed, Writing};
use crate::rules::typing::{Opened, Sequence, StatementAt};
use crate::rules::undecided::{Compared, GoesOn, Next, Waiting};
use crate::rules::value::{Environment, Local, Origin, Value};

/// The first half of a statement that binds a join point: its name, and
/// its type as written and as a value.
#[derive(Debug)]
#[must_use]
pub struct JoinBinding<U> {
    local: Local<U>,
    type_: Value<U>,
    /// Where the statement stands, before its own name.
    at: StatementAt,
    /// The term of its type, where the statement stands.
    written: Option<luminus_terms::Term>,
}

impl<U: Copy> JoinBinding<U> {
    /// The type its function is checked against.
    pub fn type_(&self) -> Value<U> {
        self.type_
    }

    /// The type its function is asked at, which the rule found a type.
    pub fn expected(&self) -> crate::rules::typed::Expected<U> {
        crate::rules::typed::Expected(self.type_)
    }

    /// Its name, in scope in its function and after the statement.
    pub fn name(&self) -> Value<U> {
        Value::Local(self.local)
    }
}

/// The first half of a statement that binds a label: its name, its type,
/// where it stands, and the type of its sequence, which its entry and
/// its body give.
#[derive(Debug)]
#[must_use]
pub struct LabelBinding<U> {
    local: Local<U>,
    type_: Value<U>,
    parameters: u32,
    at: StatementAt,
    written: Option<luminus_terms::Term>,
    result: Value<U>,
}

impl<U: Copy> LabelBinding<U> {
    /// The type its entry is walked against: that of its sequence.
    pub fn expected(&self) -> crate::rules::typed::Expected<U> {
        crate::rules::typed::Expected(self.result)
    }

    /// Its name, in scope in its entry and after the statement.
    pub fn name(&self) -> Value<U> {
        Value::Local(self.local)
    }

    /// Its type: a function type of its parameters.
    pub fn type_(&self) -> Value<U> {
        self.type_
    }
}

/// What a label leaves open to the end of its sequence: the frame of the
/// rest of it, its body.
#[derive(Debug)]
pub(crate) struct LabelFrame {
    kind: Kind,
    begun: FunctionMark,
}

/// The first step of a statement that binds a join point: the position
/// of its type is entered, and the driver walks the type there.
#[must_use]
pub struct DeclaringJoin<U> {
    inside: Environment,
    name: Option<Name>,
    of: std::marker::PhantomData<U>,
}

/// The first step of a statement that binds a label: the position of its
/// type is entered, and the driver walks the type there.
#[must_use]
pub struct DeclaringLabel<U> {
    inside: Environment,
    name: Option<Name>,
    /// The type of its sequence.
    result: Value<U>,
}

/// The type of a join point or of a label, walked in the position its
/// first step entered: taken there, and its value, which is a type.
fn declared_taken<'s, R: Run<'s>>(
    check: &mut Check<'s, R>,
    written: &Typed<R::Unknown>,
) -> Result<Value<R::Unknown>, Refusal<R::Unknown>> {
    let taken = check.take(written);
    check.leave();
    taken?;
    check.is_sort(written.type_())?;
    Ok(check.value(written)?)
}

impl<U: Copy + Eq + std::hash::Hash> DeclaringJoin<U> {
    /// The environment the type is walked in.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.inside
    }

    /// The type of a join point, walked: its name is bound from here on,
    /// its own function included, which the driver walks next against
    /// the type (`JoinBinding::function`). The writer stands inside the
    /// name.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`.
    pub fn answer<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        sequence: &mut Sequence<U>,
        written: Typed<U>,
    ) -> Result<JoinBinding<U>, Refusal<U>> {
        let type_ = declared_taken(check, &written)?;
        let entry = check.entry();
        check.room(sequence, 1);
        let name_value = check.state.region.local(type_);
        check.give_value(&mut sequence.names, name_value)?;
        check.bound_to(name_value, None, entry);
        let Value::Local(local) = name_value else {
            return Err(Wrong::Malformed.into());
        };
        check.state.region.locals[local.0].origin = Origin::Join { function: None };
        // The statement stands before its own name.
        let at = sequence.next_at();
        let written = match <R::Writing as Writing>::WRITES && sequence.writes {
            true => Some(check.statement_part(at, 0, &written)?),
            false => None,
        };
        check.named_in(sequence, self.name);
        check.join_body_begins(local);
        check.enter_held(type_, None, Given::Name)?;
        Ok(JoinBinding {
            local,
            type_,
            at,
            written,
        })
    }
}

impl<U: Copy + Eq + std::hash::Hash> DeclaringLabel<U> {
    /// The environment the type is walked in.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.inside
    }

    /// The type of a label, walked: a function type whose calls each
    /// give the type of the sequence, which is compared before anything
    /// is bound (`LabelTyped::bound`).
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, `Mismatch` where the type gives another,
    /// and the unknown the comparison waits on.
    pub fn answer<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        written: Typed<U>,
    ) -> Result<Next<'s, R, LabelTyped<U>>, Refusal<U>> {
        let result = self.result;
        let type_ = declared_taken(check, &written)?;
        // Each call of it gives the value of the sequence.
        let mut telescope = check.telescope(type_)?;
        let parameters = telescope.count() - telescope.given();
        for _ in 0..parameters {
            let parameter = check.parameter(&telescope)?;
            let variable = check.state.region.local(parameter);
            check.give(&mut telescope, variable)?;
        }
        let gives = check.result(&telescope)?;
        let typed = LabelTyped {
            name: self.name,
            type_,
            parameters,
            written,
            result,
        };
        match check.fit_or_waits(gives, result)? {
            Compared::Holds => Ok(Next::Step(typed)),
            Compared::Waits(blocked, comparison) => Ok(Next::Waits(Box::new(Waiting::new(
                typed, blocked, comparison,
            )))),
        }
    }
}

/// A join point whose function was compared with its type, and not taken
/// yet.
#[must_use]
pub struct JoinFunction<U> {
    binding: JoinBinding<U>,
    function: Typed<U>,
}

impl<U: Copy + Eq + std::hash::Hash> JoinBinding<U> {
    /// The function, walked against the type: compared with it before
    /// anything of it is taken.
    ///
    /// # Errors
    ///
    /// `Mismatch`, and the unknown the comparison waits on.
    pub fn function<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        function: Typed<U>,
    ) -> Result<Next<'s, R, JoinFunction<U>>, Refusal<U>> {
        let type_ = self.type_;
        let walked = JoinFunction {
            binding: self,
            function,
        };
        if walked.function.type_() == type_ {
            return Ok(Next::Step(walked));
        }
        let compared = check.has_type_or_waits(walked.function.type_(), type_, |check| {
            check.value(&walked.function).map_err(Refusal::from)
        });
        match compared {
            Ok(Compared::Holds) => Ok(Next::Step(walked)),
            Ok(Compared::Waits(blocked, comparison)) => Ok(Next::Waits(Box::new(Waiting::new(
                walked, blocked, comparison,
            )))),
            Err(refusal) => Err(walked.refusing(check, refusal)),
        }
    }
}

impl<U: Copy + Eq + std::hash::Hash> JoinFunction<U> {
    /// The function, taken, and the statement ends: each call of the join
    /// point inside it goes down by `order`, the positions of its
    /// binders, or it is `unbounded` where `order` is none. The answer
    /// is the name.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Recursion`.
    pub fn ends<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        sequence: &mut Sequence<U>,
        order: Option<&[u32]>,
    ) -> Result<Value<U>, Refusal<U>> {
        let Self { binding, function } = self;
        let taken = check.take(&function);
        check.join_function_ends(binding.local);
        check.leave();
        let calls = check.join_body_calls(true)?;
        taken?;
        // A loop that may not end makes the definition around it one.
        if order.is_none() {
            check.may_not_end();
        }
        if let Some(order) = order {
            let measures: Vec<Measure> = order.iter().map(|&at| Measure::Parameter(at)).collect();
            if calls
                .iter()
                .any(|passed| !goes_down(&measures, &measures, passed))
            {
                return Err(Wrong::Recursion.into());
            }
        }
        // The function stands under the statement's own name.
        let value = check.statement_part(binding.at, 1, &function)?;
        check.state.region.locals[binding.local.0].origin = Origin::Join {
            function: Some(value),
        };
        if let Some(type_) = binding.written {
            sequence.push_written(luminus_terms::Bound::Join {
                type_,
                value,
                ends: order.map_or(JoinEnds::Unbounded, |order| JoinEnds::Order(order.to_vec())),
            });
        }
        Ok(Value::Local(binding.local))
    }

    /// A refused comparison: the body of the join point ends, and the
    /// refusal is the answer.
    fn refusing<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        refusal: Refusal<U>,
    ) -> Refusal<U> {
        check.join_function_ends(self.binding.local);
        check.leave();
        match check.join_body_calls(true) {
            Ok(_) => refusal,
            Err(wrong) => wrong.into(),
        }
    }
}

impl<'s, R: Run<'s>> GoesOn<'s, R> for JoinFunction<R::Unknown> {
    type Step = Self;

    fn go_on(self, _: &mut Check<'s, R>) -> Result<Self, Refusal<R::Unknown>> {
        Ok(self)
    }

    fn refused(
        self,
        check: &mut Check<'s, R>,
        refusal: Refusal<R::Unknown>,
    ) -> Result<Self, Refusal<R::Unknown>> {
        Err(self.refusing(check, refusal))
    }
}

impl<U> crate::rules::undecided::sealed::Sealed for JoinFunction<U> {}

/// A label whose type was found to give the type of its sequence: what
/// is left is to bind its name in the sequence.
#[must_use]
pub struct LabelTyped<U> {
    name: Option<Name>,
    type_: Value<U>,
    parameters: u32,
    written: Typed<U>,
    result: Value<U>,
}

impl<U: Copy + Eq + std::hash::Hash> LabelTyped<U> {
    /// The name of the label, bound from here on, the entry included,
    /// which the driver walks next against the type of the sequence
    /// (`LabelBinding::entry`). The writer stands inside the name.
    ///
    /// # Errors
    ///
    /// `Misplaced`.
    pub fn bound<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        sequence: &mut Sequence<U>,
    ) -> Result<LabelBinding<U>, Refusal<U>> {
        let Self {
            name,
            type_,
            parameters,
            written,
            result,
        } = self;
        let entry = check.entry();
        check.room(sequence, 1 + parameters as usize);
        let name_value = check.state.region.local(type_);
        check.give_value(&mut sequence.names, name_value)?;
        check.bound_to(name_value, None, entry);
        let Value::Local(local) = name_value else {
            return Err(Wrong::Malformed.into());
        };
        check.state.region.locals[local.0].origin = Origin::Join { function: None };
        check.label_entry_begins(local);
        let at = sequence.next_at();
        let written = match <R::Writing as Writing>::WRITES && sequence.writes {
            true => Some(check.statement_part(at, 0, &written)?),
            false => None,
        };
        check.named_in(sequence, name);
        Ok(LabelBinding {
            local,
            type_,
            parameters,
            at,
            written,
            result,
        })
    }
}

impl<'s, R: Run<'s>> GoesOn<'s, R> for LabelTyped<R::Unknown> {
    type Step = Self;

    fn go_on(self, _: &mut Check<'s, R>) -> Result<Self, Refusal<R::Unknown>> {
        Ok(self)
    }
}

impl<U> crate::rules::undecided::sealed::Sealed for LabelTyped<U> {}

/// A label whose entry was compared with the type of its sequence, and
/// not taken yet.
#[must_use]
pub struct LabelEntry<U> {
    binding: LabelBinding<U>,
    entry: Typed<U>,
}

impl<U: Copy + Eq + std::hash::Hash> LabelBinding<U> {
    /// The entry, walked against the type of the sequence: compared with
    /// it before anything of it is taken.
    ///
    /// # Errors
    ///
    /// `Mismatch`, and the unknown the comparison waits on.
    pub fn entry<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        entry: Typed<U>,
    ) -> Result<Next<'s, R, LabelEntry<U>>, Refusal<U>> {
        let result = self.result;
        let walked = LabelEntry {
            binding: self,
            entry,
        };
        if walked.entry.type_() == result {
            return Ok(Next::Step(walked));
        }
        let compared = check.has_type_or_waits(walked.entry.type_(), result, |check| {
            check.value(&walked.entry).map_err(Refusal::from)
        })?;
        match compared {
            Compared::Holds => Ok(Next::Step(walked)),
            Compared::Waits(blocked, comparison) => Ok(Next::Waits(Box::new(Waiting::new(
                walked, blocked, comparison,
            )))),
        }
    }
}

impl<U: Copy + Eq + std::hash::Hash> LabelEntry<U> {
    /// How many parameters the label has.
    #[must_use]
    pub fn parameters(&self) -> usize {
        self.binding.parameters as usize
    }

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
    pub fn ends<'s, R: Run<'s, Unknown = U>>(
        self,
        check: &mut Check<'s, R>,
        sequence: &mut Sequence<U>,
        names: &[Option<Name>],
    ) -> Result<Vec<Value<U>>, Refusal<U>> {
        let Self { binding, entry } = self;
        if names.len() != binding.parameters as usize {
            return Err(Wrong::Malformed.into());
        }
        check.take(&entry)?;
        let mut telescope = check.telescope(binding.type_)?;
        let kind = check.telescope_kind(&telescope)?;
        if let Some(type_) = binding.written {
            let value = check.statement_part(binding.at, 1, &entry)?;
            sequence.push_written(luminus_terms::Bound::Join {
                type_,
                value,
                ends: JoinEnds::Rest(binding.parameters),
            });
        }
        // The rest of the sequence is the body of the label.
        check.join_body_begins(binding.local);
        let of_caller = check.function_of_caller();
        let begun = check.function_begins(Kinded::Is(kind), crate::rules::count::Framed::Label);
        if kind == Kind::Erased {
            check.enter_erased();
        }
        let mut bound = Vec::with_capacity(names.len());
        for &name in names {
            let mark = check.next_binder(&telescope)?.mark;
            let type_ = check.parameter(&telescope)?;
            let parameter = check.state.region.local(type_);
            bound.push(parameter);
            check.give(&mut telescope, parameter)?;
            check.give_value(&mut sequence.names, parameter)?;
            check.bound(parameter, mark, None, 0);
            if of_caller.is_some() {
                check.parameter_of_caller(parameter);
            }
            check.named_in(sequence, name);
        }
        check.label_entered(&bound);
        check.enter_result(binding.result);
        sequence
            .opened
            .push(Opened::Label(LabelFrame { kind, begun }));
        Ok(bound)
    }
}

impl<'s, R: Run<'s>> GoesOn<'s, R> for LabelEntry<R::Unknown> {
    type Step = Self;

    fn go_on(self, _: &mut Check<'s, R>) -> Result<Self, Refusal<R::Unknown>> {
        Ok(self)
    }
}

impl<U> crate::rules::undecided::sealed::Sealed for LabelEntry<U> {}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a statement that binds a join point: its type is a
    /// type, its name is bound from here on, its own function included,
    /// and the function is then walked against the type. Its steps: the
    /// type, walked in the position this enters (`DeclaringJoin::answer`);
    /// the function, compared with the type (`JoinBinding::function`);
    /// then the statement ends (`JoinFunction::ends`).
    pub fn join_begins(
        &mut self,
        node: Over<'s, R>,
        name: Option<Name>,
    ) -> DeclaringJoin<R::Unknown> {
        let inside = self.run.writing().environment(node);
        self.enter_type();
        DeclaringJoin {
            inside,
            name,
            of: std::marker::PhantomData,
        }
    }

    /// What each argument of each call of the join point in work is, of
    /// its binders: what its list is found from.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn join_calls(&mut self) -> Result<Vec<Box<[crate::rules::termination::Passed]>>, Wrong> {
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
        node: Over<'s, R>,
        sequence: &Sequence<R::Unknown>,
        name: Option<Name>,
    ) -> Result<DeclaringLabel<R::Unknown>, Refusal<R::Unknown>> {
        let result = sequence
            .expected()
            .ok_or(Wrong::SequenceUnexpected)?
            .type_();
        let inside = self.run.writing().environment(node);
        self.enter_type();
        Ok(DeclaringLabel {
            inside,
            name,
            result,
        })
    }

    /// The end of the rest of a sequence a label opened, where its
    /// sequence ends: the body of the label ends, and it calls no label.
    pub(crate) fn label_frame_ends(&mut self, frame: LabelFrame) -> Result<(), Wrong> {
        self.leave();
        if frame.kind == Kind::Erased {
            self.leave();
        }
        self.rest_ends(Kinded::Is(frame.kind), frame.begun);
        if !self.join_body_calls(true)?.is_empty() {
            return Err(Wrong::Recursion);
        }
        Ok(())
    }
}
