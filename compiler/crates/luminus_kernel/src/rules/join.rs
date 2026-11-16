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
use crate::rules::typing::{Opened, Sequence, StatementAt, refusal};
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

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a statement that binds a join point: its type, which
    /// `declared` walks, is a type, its name is bound from here on, its
    /// own function included, and the function is then walked against
    /// the type, before `join_ends`. The writer stands inside the name.
    ///
    /// # Errors
    ///
    /// `NotAType`, and what `declared` refuses.
    pub fn join_begins<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        sequence: &mut Sequence<R::Unknown>,
        name: Option<Name>,
        declared: impl FnOnce(&mut Self, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<JoinBinding<R::Unknown>, E> {
        let inside = self.run.writing().environment(node);
        self.enter_type();
        let written = declared(self, inside).and_then(|written| {
            self.take(&written).map_err(refusal)?;
            Ok(written)
        });
        self.leave();
        let written = written?;
        self.is_sort(written.type_())?;
        let type_ = self.value(&written).map_err(refusal)?;
        let entry = self.entry();
        self.room(sequence, 1);
        let name_value = self.state.region.local(type_);
        self.give_value(&mut sequence.names, name_value)
            .map_err(refusal)?;
        self.bound_to(name_value, None, entry);
        let Value::Local(local) = name_value else {
            return Err(refusal(Wrong::Malformed));
        };
        self.state
            .region
            .held_as(local, Origin::Join { function: None });
        // The statement stands before its own name.
        let at = sequence.next_at();
        let written = match <R::Writing as Writing>::WRITES && sequence.writes {
            true => Some(self.statement_part(at, 0, &written).map_err(refusal)?),
            false => None,
        };
        self.named_in(sequence, name);
        self.join_body_begins(local);
        self.enter_held(type_, None, Given::Name).map_err(refusal)?;
        Ok(JoinBinding {
            local,
            type_,
            at,
            written,
        })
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

    /// The second half: the function was walked against the type. Each
    /// call of it inside it goes down by `order`, the positions of its
    /// binders, or it is `unbounded` where `order` is none. The answer
    /// is the name.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, `Recursion`.
    pub fn join_ends(
        &mut self,
        sequence: &mut Sequence<R::Unknown>,
        binding: JoinBinding<R::Unknown>,
        value: Typed<R::Unknown>,
        order: Option<&[u32]>,
    ) -> Result<Value<R::Unknown>, Refusal<R::Unknown>> {
        let taken = self.value_at::<Refusal<R::Unknown>>(&value, self.expected(binding.type_));
        self.join_function_ends(binding.local);
        self.leave();
        let calls = self.join_body_calls(true)?;
        taken?;
        // A loop that may not end makes the definition around it one.
        if order.is_none() {
            self.may_not_end();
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
        let function = self.statement_part(binding.at, 1, &value)?;
        self.state.region.held_as(
            binding.local,
            Origin::Join {
                function: Some(function),
            },
        );
        if let Some(type_) = binding.written {
            sequence.push_written(luminus_terms::Bound::Join {
                type_,
                value: function,
                ends: order.map_or(JoinEnds::Unbounded, |order| JoinEnds::Order(order.to_vec())),
            });
        }
        Ok(Value::Local(binding.local))
    }

    /// The rule of a statement that binds a label: a join point whose
    /// body is the rest of its sequence, from the next statement on, and
    /// whose entry, the code that runs where it stands, is the value of
    /// the sequence from here. Its type, which `declared` walks, is a
    /// function type to the type of the sequence; its name is bound from
    /// here on, the entry included, which the driver walks next against
    /// the type of the sequence, before `label_ends`.
    ///
    /// So the code after a part that jumps is one more statement of the
    /// same sequence, and nothing nests for the number of such parts.
    ///
    /// # Errors
    ///
    /// `SequenceUnexpected` where the sequence has no type yet,
    /// `NotAType`, `Mismatch` where the type gives another, and what
    /// `declared` refuses.
    pub fn label_begins<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        sequence: &mut Sequence<R::Unknown>,
        name: Option<Name>,
        declared: impl FnOnce(&mut Self, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<LabelBinding<R::Unknown>, E> {
        let result = sequence
            .expected()
            .ok_or(refusal::<_, E>(Wrong::SequenceUnexpected))?
            .type_();
        let inside = self.run.writing().environment(node);
        self.enter_type();
        let written = declared(self, inside).and_then(|written| {
            self.take(&written).map_err(refusal)?;
            Ok(written)
        });
        self.leave();
        let written = written?;
        self.is_sort(written.type_())?;
        let type_ = self.value(&written).map_err(refusal)?;
        // Each call of it gives the value of the sequence.
        let mut telescope = self.telescope(type_)?;
        let parameters = telescope.count() - telescope.given();
        for _ in 0..parameters {
            let parameter = self.parameter(&telescope).map_err(refusal)?;
            let variable = self.state.region.local(parameter);
            self.give(&mut telescope, variable).map_err(refusal)?;
        }
        let gives = self.result(&telescope).map_err(refusal)?;
        self.fits_kept(gives, result)?;
        let entry = self.entry();
        self.room(sequence, 1 + parameters as usize);
        let name_value = self.state.region.local(type_);
        self.give_value(&mut sequence.names, name_value)
            .map_err(refusal)?;
        self.bound_to(name_value, None, entry);
        let Value::Local(local) = name_value else {
            return Err(refusal(Wrong::Malformed));
        };
        self.state
            .region
            .held_as(local, Origin::Join { function: None });
        self.label_entry_begins(local);
        let at = sequence.next_at();
        let written = match <R::Writing as Writing>::WRITES && sequence.writes {
            true => Some(self.statement_part(at, 0, &written).map_err(refusal)?),
            false => None,
        };
        self.named_in(sequence, name);
        Ok(LabelBinding {
            local,
            type_,
            at,
            written,
            result,
        })
    }

    /// The second half: the entry was walked against the type of the
    /// sequence. The parameters are bound, each named as `named` says,
    /// and the rest of the sequence is the label's body: code of the
    /// function around it, as a join point's function is, that reads no
    /// value used once from before the label (`JoinCaptured`) and never
    /// calls the label (`Recursion`), which `sequence_ends` closes.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`.
    pub fn label_ends(
        &mut self,
        sequence: &mut Sequence<R::Unknown>,
        binding: LabelBinding<R::Unknown>,
        entry: Typed<R::Unknown>,
        mut named: impl FnMut(&mut Self, usize, Value<R::Unknown>) -> Option<Name>,
    ) -> Result<(), Refusal<R::Unknown>> {
        self.part_at::<Refusal<R::Unknown>>(&entry, self.expected(binding.result))?;
        let mut telescope = self.telescope(binding.type_)?;
        let parameters = telescope.count() - telescope.given();
        let kind = self.telescope_kind(&telescope)?;
        if let Some(type_) = binding.written {
            let value = self.statement_part(binding.at, 1, &entry)?;
            sequence.push_written(luminus_terms::Bound::Join {
                type_,
                value,
                ends: JoinEnds::Rest(parameters),
            });
        }
        // The rest of the sequence is the body of the label.
        self.join_body_begins(binding.local);
        let of_caller = self.function_of_caller();
        let begun = self.function_begins(Kinded::Is(kind), crate::rules::count::Framed::Label);
        if kind == Kind::Erased {
            self.enter_erased();
        }
        let mut bound = Vec::with_capacity(parameters as usize);
        for position in 0..parameters as usize {
            let mark = self.next_binder(&telescope)?.mark;
            let type_ = self.parameter(&telescope)?;
            let parameter = self.state.region.local(type_);
            bound.push(parameter);
            self.give(&mut telescope, parameter)?;
            self.give_value(&mut sequence.names, parameter)?;
            self.bound(parameter, mark, None, 0);
            if of_caller.is_some() {
                self.parameter_of_caller(parameter);
            }
            let name = named(self, position, parameter);
            self.named_in(sequence, name);
        }
        self.label_entered(&bound);
        self.enter_result(binding.result);
        sequence
            .opened
            .push(Opened::Label(LabelFrame { kind, begun }));
        Ok(())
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
