//! The type of a value that waits, as conversion reads it for eta and for
//! proofs, and the type a `match` takes what it waits on at.
//!
//! The type of a value that waits is the type of its head, then one step
//! for each elimination: O(the eliminations) the first time, kept for the
//! neutral, O(1) after.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Region::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::comparison::machine::Answer;
use crate::layer::Converting;
use crate::value::{Elimination, Environment, Head, Local, Value};
use luminus_terms::Known;
use luminus_terms::Read as _;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::{Refusal, Wrong};

impl<'s> Converting<'s> {
    /// The type a `match` takes a value that waits at: its type, where
    /// an `Array(T, n)` is the list of its cells, `List(Content(T))`
    /// (`language/memory.md`, Arrays), as the `match` on a list it is
    /// given to reads it. Every reader of the constructors of what a
    /// `match` waits on asks it. None where the type is not found.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides type_of_waiting): the one answer: the type a match takes what it waits on at
    pub fn matched_type(&mut self, waiting: Value) -> Answer<Option<Value>> {
        let Some(type_) = self.type_of_waiting(waiting)? else {
            return Ok(None);
        };
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.state().region())
        else {
            return Ok(Some(type_));
        };
        let (
            Some(Known::Former {
                cells: Some([list, content]),
                ..
            }),
            Some(given),
        ) = (self.known_name(node.global()), node.arguments())
        else {
            return Ok(Some(type_));
        };
        let held = self
            .state()
            .region()
            .argument(given, 0)
            .ok_or(Wrong::malformed())?;
        if let Some(content) = self.library_applied(
            luminus_work::stated::StatedRow::Alone(Known::Content),
            Known::Content,
            &[held],
        )? && let Some(cells) = self.library_applied(
            luminus_work::stated::StatedRow::Alone(Known::List),
            Known::List,
            &[content],
        )? {
            return Ok(Some(cells));
        }
        let reading = node.mention().reading();
        let content = self.companion(node.global(), content)?;
        let content = self.known_value(content, reading)?;
        let list = self.companion(node.global(), list)?;
        let list = self.known_value(list, reading)?;
        let content = self.applied_to(content, &[held])?;
        Ok(Some(self.applied_to(list, &[content])?))
    }

    /// A value applied to values, as evaluation applies it. O(the values)
    /// beside what the application computes.
    ///
    /// # Errors
    ///
    /// What applying it refuses.
    pub(crate) fn applied_to(&mut self, function: Value, values: &[Value]) -> Result<Value, Wrong> {
        if values.is_empty() {
            return Ok(function);
        }
        let given = self.state_mut().values().reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.state_mut()
                .values()
                .give(given, position as u32, *value);
        }
        Ok(self.evaluating(|machine, work| machine.applied(work, function, given))?)
    }

    /// The head of a family of types: a function opened under a new
    /// variable of each of its binders, to the weak head of its body,
    /// again while that is a function; any other value at its weak head.
    /// So a trait at `function (part: Part) { Access(at, content, part =
    /// part) }` is at the former `Access` (`luminus_checker_asking`,
    /// `instances.rs`, `slot_of`). O(the binders) beside the evaluation.
    ///
    /// # Errors
    ///
    /// What evaluating the body refuses.
    pub fn family_head(&mut self, value: Value) -> Result<Value, Wrong> {
        // The head of a family as it stands, which the table reads a
        // slot by: a head not known yet is no slot (`slot_of`).
        let mut value = self.weak_head(value)?;
        while let Some((_, body)) = self.opened_function_read(value.as_it_stands())? {
            value = self.weak_head(body)?;
        }
        Ok(value)
    }

    /// A function opened: a new variable for each of its binders, of its
    /// type, and its body at them. None where the value is no function;
    /// the wait where its head is not known yet. O(its binders).
    ///
    /// # Errors
    ///
    /// The wait, and what evaluating the binders refuses.
    pub(crate) fn opened_function(
        &mut self,
        value: Value,
    ) -> luminus_work::run::Rule<Option<(Vec<Local>, Value)>> {
        let settled = self.settled_head(value)?;
        Ok(self.opened_function_read(settled)?)
    }

    /// A head read opened as a function (`opened_function`): of a
    /// `Settled` head, or of a value read as it stands by a reader that
    /// says so.
    fn opened_function_read(
        &mut self,
        head: impl Into<crate::value::AsItStands>,
    ) -> Result<Option<(Vec<Local>, Value)>, Wrong> {
        let Some(closure) = head.into().function() else {
            return Ok(None);
        };
        let closure = self.state().region()[closure];
        let (_, count, Some(body)) = self.state().shape(self.work(), closure)? else {
            return Err(Wrong::malformed());
        };
        let frame = self
            .state_mut()
            .values()
            .frame(closure.environment(), count);
        let mut locals = Vec::with_capacity(count);
        for position in 0..count {
            let binder = self.state().binder(self.work(), closure, position)?;
            let type_ = self.evaluating(|machine, work| {
                machine.evaluate(
                    work,
                    closure.instance(),
                    binder.type_,
                    Environment::of(closure.environment(), frame, position as u32),
                )
            })?;
            let local = self.state_mut().values().local(type_);
            self.state_mut()
                .values()
                .give_in_frame(frame, position as u32, local);
            locals.push(local);
        }
        let body = self.evaluating(|machine, work| {
            machine.evaluate(
                work,
                closure.instance(),
                body,
                Environment::of(closure.environment(), frame, count as u32),
            )
        })?;
        Ok(Some((locals, body)))
    }

    /// The type of a value that waits: a variable, a neutral, whose head
    /// may be an unknown read where it was made, or what a declared
    /// member gives; none where it is not found. An unknown
    /// solved is read through, so the answer is the same whether or not
    /// a collection has written its solution in its place.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(decides spine_step): the type each node of a waiting value is taken at
    // tidy(decides type_of_waiting): its definition
    // tidy(ends): the neutrals a neutral eliminates, each made before it
    pub fn type_of_waiting(&mut self, waiting: Value) -> Answer<Option<Value>> {
        let waiting = self.evaluating(|machine, work| machine.force(work, waiting))?;
        let neutral = match waiting {
            Value::Local(local) => return Ok(Some(self.state().region()[local].type_())),
            Value::Neutral(neutral) => neutral,
            // What a declared member gives, with no elimination after it.
            Value::Rigid(rigid)
                if {
                    let global = self.state().region()[rigid].global();
                    self.evaluating(|machine, work| machine.has_no_body(work, global))
                } =>
            {
                return self.member_gives(rigid);
            }
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return Ok(None),
        };
        // The eliminations from the neutral in to its head, or to one
        // whose type is kept. The type of each rests on what was read
        // for those below it.
        let start = self.reading_starts();
        let mut pending = Vec::new();
        let mut at = Some(neutral);
        let mut type_ = None;
        while let Some(neutral) = at {
            if self.limits().tuning.shortcuts.neutral_types
                && let Some(kept) = {
                    let (memos, work) = self.memos_and_writer();
                    memos
                        .neutral_types
                        .get(neutral, |unknown| work.solution(unknown).is_none())
                }
            {
                type_ = Some(self.state_mut().values().answer(kept));
                break;
            }
            pending.push(neutral);
            at = self.state().region()[neutral].of();
        }
        while let Some(neutral) = pending.pop() {
            let node = self.state().region()[neutral];
            let (before, eliminated) = match (type_, node.of()) {
                (Some(type_), Some(of)) => (type_, Value::Neutral(of)),
                _ => match node.head() {
                    Head::Local(local) => {
                        (self.state().region()[local].type_(), Value::Local(local))
                    }
                    Head::Definition(mention) => (
                        self.evaluating(|machine, work| machine.declared_type(work, mention))?,
                        Value::Neutral(neutral),
                    ),
                    Head::Cast(cast) => (self.state().region()[cast].to(), Value::Neutral(neutral)),
                    // What a declared member gives at its arguments.
                    Head::Member(rigid) => {
                        let Some(gives) = self.member_gives(rigid)? else {
                            return Ok(None);
                        };
                        (gives, Value::Rigid(rigid))
                    }
                    Head::Join(sequence, cursor) => {
                        let node = self.state().region()[sequence];
                        let type_ = self.evaluating(|machine, work| {
                            machine
                                .join_statement(work, node, cursor)
                                .map(|(type_, _, _)| type_)
                        })?;
                        let type_ = self.evaluating(|machine, work| {
                            machine.evaluate(work, node.instance(), type_, node.environment())
                        })?;
                        (type_, Value::Neutral(neutral))
                    }
                    // A decided hole is of its goal.
                    Head::Decided(closure) => {
                        let node = self.state().region()[closure];
                        let Some((goal, _, _)) = self
                            .state()
                            .form(self.work(), node.instance(), node.term())
                            .decided()
                        else {
                            return Err(Wrong::malformed());
                        };
                        let type_ = self.evaluating(|machine, work| {
                            machine.evaluate(work, node.instance(), goal, node.environment())
                        })?;
                        (type_, Value::Neutral(neutral))
                    }
                    // A move, and an array that repeats an item a count
                    // that is no closed number, is of the type its term
                    // states.
                    Head::Unopened(closure) => {
                        let node = self.state().region()[closure];
                        let stated =
                            match self.state().form(self.work(), node.instance(), node.term()) {
                                luminus_terms::Form::Primitive {
                                    type_,
                                    primitive:
                                        luminus_terms::Primitive::Cut { .. }
                                        | luminus_terms::Primitive::CutThrough { .. }
                                        | luminus_terms::Primitive::Mend { .. }
                                        | luminus_terms::Primitive::MendThrough { .. }
                                        | luminus_terms::Primitive::RepeatedArray { .. },
                                } => type_,
                                luminus_terms::Form::Variable(_)
                                | luminus_terms::Form::Mention(..)
                                | luminus_terms::Form::Sort(..)
                                | luminus_terms::Form::FunctionType { .. }
                                | luminus_terms::Form::Function { .. }
                                | luminus_terms::Form::Application { .. }
                                | luminus_terms::Form::Sequence { .. }
                                | luminus_terms::Form::Match(..)
                                | luminus_terms::Form::TupleType { .. }
                                | luminus_terms::Form::Tuple { .. }
                                | luminus_terms::Form::Projection { .. }
                                | luminus_terms::Form::Primitive { .. }
                                | luminus_terms::Form::Cast { .. }
                                | luminus_terms::Form::Decided { .. }
                                | luminus_terms::Form::Ap { .. }
                                | luminus_terms::Form::Number { .. }
                                | luminus_terms::Form::Offset { .. }
                                | luminus_terms::Form::List { .. }
                                | luminus_terms::Form::Unknown { .. } => {
                                    return Err(Wrong::malformed());
                                }
                            };
                        let type_ = self.evaluating(|machine, work| {
                            machine.evaluate(work, node.instance(), stated, node.environment())
                        })?;
                        (type_, Value::Neutral(neutral))
                    }
                    // An unknown read where it was made is of the type it
                    // was made at, whatever it comes to: so is each
                    // elimination of it, as `A.Owned` of an allocator `A`
                    // not found yet.
                    Head::Unknown(flexible) => {
                        let node = self.state().region()[flexible];
                        let unknown = node.unknown();
                        match self.entries().type_of(unknown) {
                            Some(type_)
                                if self.entries().environment(unknown)
                                    == Some(node.environment()) =>
                            {
                                (type_, Value::Unknown(flexible))
                            }
                            _ => return Ok(None),
                        }
                    }
                    Head::Ap(_) => return Ok(None),
                },
            };
            let after = match node.elimination() {
                None => before,
                Some(Elimination::Apply(arguments)) => {
                    let Some(closure) = self.weak_head(before)?.as_it_stands().function_type()
                    else {
                        return Ok(None);
                    };
                    let mut telescope = self.telescope_of(closure)?;
                    for position in 0..arguments.count() {
                        let argument = self.state().region().argument(arguments, position);
                        self.give(&mut telescope, argument.ok_or(Wrong::malformed())?)?;
                    }
                    match self.call_result(eliminated, &telescope) {
                        Ok(result) => result,
                        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                            return Err(wrong);
                        }
                        Err(Refusal::Stuck(_)) => return Ok(None),
                    }
                }
                Some(Elimination::Case(closure, cursor)) => {
                    let node = self.state().region()[closure];
                    self.evaluating(|machine, work| {
                        let motive = machine.case_at(work, node, cursor)?.motive();
                        machine.enter_branch(work, node, motive, &[eliminated])
                    })?
                }
                Some(Elimination::Address(type_, _)) => {
                    let node = self.state().region()[type_];
                    self.evaluating(|machine, work| {
                        machine.evaluate(work, node.instance(), node.term(), node.environment())
                    })?
                }
                // Read through the constructor the value is at, or the one
                // its type leaves, as the rule of a field reads it
                // (`record_by_constructor`): a field of a value of a `type`
                // with an index is of a type too.
                Some(Elimination::Project(field)) => {
                    let record = match self.record_by_constructor(before, Some(eliminated)) {
                        Ok(record) => record.map(|(record, _)| record),
                        Err(Refusal::Stuck(_)) => None,
                        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                            return Err(wrong);
                        }
                    };
                    let Some(record) = record else {
                        return Ok(None);
                    };
                    let fields = record.fields();
                    let (Some(mut telescope), true) = (record.telescope, field < fields) else {
                        return Ok(None);
                    };
                    for earlier in 0..field {
                        let projected = self.evaluating(|machine, work| {
                            machine.project(work, eliminated, earlier)
                        })?;
                        self.give(&mut telescope, projected)?;
                    }
                    self.parameter(&telescope)?
                }
            };
            let reads = self.reads_since(start);
            self.conversion_memos
                .neutral_types
                .keep(neutral, after, reads);
            type_ = Some(after);
        }
        Ok(type_)
    }
}
