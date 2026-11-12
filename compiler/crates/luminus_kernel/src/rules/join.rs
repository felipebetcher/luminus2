//! The join point (`language/values.md`, `loop`, The translation): a
//! function bound by a statement of a sequence, typed in the scope around
//! it, whose name is never a value. A `loop` is one called where it is
//! written, a function written in a body that calls itself is one called
//! by a function, and so is a row of a `match` that several leaves take.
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

use luminus_terms::{Measure, Name};

use crate::rules::check::Check;
use crate::rules::count::Given;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::termination::goes_down;
use crate::rules::typed::{Over, Typed, Writing};
use crate::rules::typing::{Sequence, StatementAt, refusal};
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
        self.enter_erased();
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
        self.state.region.locals[local.0].origin = Origin::Join { function: None };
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
        self.state.region.locals[binding.local.0].origin = Origin::Join {
            function: Some(function),
        };
        if let Some(type_) = binding.written {
            sequence.push_written(luminus_terms::Bound::Join {
                type_,
                value: function,
                order: order.map(<[u32]>::to_vec),
            });
        }
        Ok(Value::Local(binding.local))
    }
}
