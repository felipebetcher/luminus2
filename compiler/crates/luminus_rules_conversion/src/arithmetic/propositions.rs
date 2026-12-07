//! **A proposition** is read by its head as it stands, before it is
//! computed: `m <= n` at the `Natural` (the member stated `LessOrEqual`)
//! is the fact `n - m >= 0`, an `Equal` at the `Natural` or the `Integer`
//! two facts, `Empty` a fact below zero. A function type whose binders
//! are facts is a guarded fact, its result the terms; to `Empty` it is
//! the negation, and a negation of one `Equal` a difference. Where the
//! head is none of those it is opened one step and read again, so
//! `a < b` is read through its definition as `.Successor(a) <= b`, and
//! `Not(P)` as the function type it is. A record says what its fields
//! say, each read under a new variable for those before it, so a `type`
//! met again inside its own fields at the same parameters, as they
//! stand, says again what it said over new variables: it counts once
//! (`language/theory.md`, What a type is made of, Cycles), and a record
//! that holds itself is read to its first return. A proposition that
//! comes to none states nothing.
//!
//! Time: O(the heads read). A record of a `type` is compared as it stands
//! with each record of its constructor whose fields are being read around
//! it. Space: the records whose fields are being read.
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::polynomials::add;
use crate::arithmetic::polynomials::negation;
use crate::arithmetic::reader::Opened;
use crate::arithmetic::reader::Reader;
use crate::arithmetic::reader::Reading;
use crate::arithmetic::reader::Said;
use crate::arithmetic::reader::Sort;
use crate::arithmetic::reader::Source;
use crate::arithmetic::reader::Unread;
use crate::layer::Converting;
use crate::rules_only::KnownForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::types::goals::GoalHead;
use crate::value::Value;
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::Integer;
use luminus_terms::arithmetic::{Form, Guarded};
use luminus_terms::{Known, Operation};
use luminus_values::numbers::Computed;
use luminus_values::value::ValueForm;

/// How a hypothesis relates two values of one type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Relation {
    /// `a == b`.
    Equal,
    /// `Not(a == b)`.
    Differ,
    /// `Not(Not(a == b))`.
    NotDiffer,
}

/// A hypothesis of two values of one type: how it relates them, their
/// type and the two values.
#[derive(Clone, Copy, Debug)]
pub struct Related {
    pub relation: Relation,
    pub of: Value,
    pub left: Value,
    pub right: Value,
}

impl<'s> Converting<'_, 's> {
    /// What a hypothesis says of two values of one type, for the
    /// hypotheses the checker makes through a view (`language/proofs.md`,
    /// Hypotheses the checker makes, group 1) and for a niche: an `Equal`,
    /// its negation, or the negation of that, with the type and the two
    /// sides. None for any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn relation(&mut self, type_: Value) -> Result<Option<Related>, Wrong> {
        let mut negations = 0;
        let mut at = type_;
        loop {
            let read = self.weak_head(at)?.as_it_stands();
            if let Some(equality) = self.equality_read(read) {
                let relation = match negations {
                    0 => Relation::Equal,
                    1 => Relation::Differ,
                    2 => Relation::NotDiffer,
                    _ => return Ok(None),
                };
                return Ok(Some(Related {
                    relation,
                    of: equality.of,
                    left: equality.left,
                    right: equality.right,
                }));
            }
            match self.negated(at)? {
                Some(inner) if negations < 2 => {
                    negations += 1;
                    at = inner;
                }
                _ => return Ok(None),
            }
        }
    }

    /// `P` of a function type from one `P` to `Empty`.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn negated(&mut self, type_: Value) -> Result<Option<Value>, Wrong> {
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != 1 {
            return Ok(None);
        }
        let binder = self.parameter(&telescope)?;
        self.bind(&mut telescope)?;
        let result = self.result(&telescope)?;
        let Some(node) = self
            .weak_head(result)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        Ok(matches!(self.known_name(node.global()), Some(Known::Empty)).then_some(binder))
    }

    /// The binders and the result of a goal that is a function type to a
    /// goal, each binder a new variable. None for any other type.
    pub(super) fn goal_function(&mut self, goal: Value) -> Result<Option<Opened>, Wrong> {
        let mut opened: Option<Opened> = None;
        self.goal_head(
            goal,
            &mut |check, function| {
                if opened.is_some() {
                    return Ok::<_, Wrong>(None);
                }
                let Some(closure) = function.as_it_stands().function_type() else {
                    return Ok(None);
                };
                let mut telescope = check.telescope_of(closure)?;
                let mut binders = Vec::with_capacity(telescope.count() as usize);
                for _ in 0..telescope.count() {
                    binders.push(check.parameter(&telescope)?);
                    check.bind(&mut telescope)?;
                }
                let result = check.result(&telescope)?;
                opened = Some(Opened { binders, result });
                // The first function type is the goal's: what is under it
                // is read as its result.
                Ok(None)
            },
            &mut |check, head| Ok(check.is_goal_form(head)?.then_some(())),
        )?;
        Ok(opened)
    }

    /// Whether a value, as it stands, has the head of a goal form.
    fn is_goal_form(&mut self, value: Value) -> Result<bool, Wrong> {
        if let Some(neutral) = value.as_it_stands().neutral()
            && let Some(call) = self.machine.computed_call(self.writer, neutral)
        {
            return Ok(matches!(
                call.computed(),
                Computed::Operation(Operation::LessOrEqual { .. })
            ));
        }
        if let Some(node) = value.as_it_stands().member_applied(self.machine.region()) {
            return Ok(matches!(
                self.known_name(node.global()),
                Some(Known::Equal { .. } | Known::Empty)
            ));
        }
        Ok(false)
    }

    /// What a proposition says, read by its head.
    pub(super) fn proposition(
        &mut self,
        reader: &mut Reader,
        type_: Value,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let read = self.goal_head(type_, &mut |_, _| Ok(None), &mut |check, value| {
            check.machine.step()?;
            check.said_at(reader, value)
        })?;
        Ok(match read {
            GoalHead::Stopped(said, _) => said,
            GoalHead::Waits(_) => Err(Unread),
            GoalHead::Result(_) => Ok(Said::Nothing),
        })
    }

    /// What a proposition read to a head says there: an order, `Empty`,
    /// `Unit`, an equation, a guarded fact, or the facts of a record of
    /// propositions. None at any other head, which is opened a step.
    fn said_at(
        &mut self,
        reader: &mut Reader,
        value: Value,
    ) -> Result<Option<Result<Said, Unread>>, Wrong> {
        match value.as_it_stands() {
            ValueForm::Neutral(neutral) => {
                if let Some(said) = self.fraction_order(reader, neutral)? {
                    return Ok(Some(said));
                }
                if let Some(call) = self.machine.computed_call(self.writer, neutral)
                    && matches!(
                        call.computed(),
                        Computed::Operation(Operation::LessOrEqual { .. })
                    )
                {
                    let (low, high) = (
                        self.machine.operand(&call, 0)?,
                        self.machine.operand(&call, 1)?,
                    );
                    let low = match self.read_number(reader, low, Sort::Natural)? {
                        Ok(low) => low,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    let mut high = match self.read_number(reader, high, Sort::Natural)? {
                        Ok(high) => high,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    add(&mut high, low, &Integer::from(-1));
                    return Ok(Some(Ok(Said::Facts(vec![reader.form(high)]))));
                }
                if let Some((Operation::LessOrEqual { .. }, Sort::Integer, operands)) =
                    self.operation_call(reader, neutral)?
                {
                    let low = match self.read_number(reader, operands[0], Sort::Integer)? {
                        Ok(low) => low,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    let mut high = match self.read_number(reader, operands[1], Sort::Integer)? {
                        Ok(high) => high,
                        Err(unread) => return Ok(Some(Err(unread))),
                    };
                    add(&mut high, low, &Integer::from(-1));
                    return Ok(Some(Ok(Said::Facts(vec![reader.form(high)]))));
                }
            }
            ValueForm::Rigid(rigid) => {
                let node = self.machine.region()[rigid];
                match self.known_name(node.global()) {
                    Some(Known::Empty) => return Ok(Some(Ok(Said::Empty))),
                    Some(Known::Unit) => return Ok(Some(Ok(Said::Holds))),
                    Some(Known::Equal { .. }) => return self.equation(reader, value).map(Some),
                    _ => {}
                }
            }
            ValueForm::FunctionType(closure) => {
                return self.guarded_fact(reader, closure).map(Some);
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => {}
        }
        if !(value.as_it_stands().tuple_type().is_some()
            || value
                .as_it_stands()
                .member_applied(self.machine.region())
                .is_some())
        {
            return Ok(None);
        }
        let type_ = self.weak_head(value)?;
        let Some(record) = self.record_read(type_.as_it_stands())? else {
            return Ok(None);
        };
        let Some(mut telescope) = record.telescope else {
            return Ok(None);
        };
        let Some(constructor) = record.constructor else {
            return self.read_fields(reader, &mut telescope).map(Some);
        };
        let constructor = constructor.global();
        for &(other, before) in &reader.records {
            if self.machine.same_global(other, constructor)
                && self.converts_as_it_stands(before, type_)?
            {
                return Ok(Some(Ok(Said::Nothing)));
            }
        }
        reader.records.push((constructor, type_));
        let said = self.read_fields(reader, &mut telescope);
        reader.records.pop();
        said.map(Some)
    }

    /// What the fields of a record of propositions say, each under a new
    /// variable for those before it: all of it.
    fn read_fields(
        &mut self,
        reader: &mut Reader,
        telescope: &mut crate::types::telescope::Telescope,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let mut each = Vec::new();
        while telescope.given() < telescope.count() {
            let field = self.parameter(telescope)?;
            match self.nested(|check| check.proposition(reader, field))? {
                Ok(said) => each.push(said),
                Err(unread) => return Ok(Err(unread)),
            }
            self.bind(telescope)?;
        }
        Ok(Ok(Said::All(each)))
    }

    /// What an `Equal` says: two facts at the `Natural` or the
    /// `Integer`, and nothing at any other type.
    fn equation(
        &mut self,
        reader: &mut Reader,
        type_: Value,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let read = self.weak_head(type_)?.as_it_stands();
        let Some(equality) = self.equality_read(read) else {
            return Ok(Ok(Said::Nothing));
        };
        let of = self.weak_head(equality.of)?;
        if self.machine.flexible(of).is_some() {
            return Ok(Err(Unread));
        }
        let read = self.weak_head(of)?.as_it_stands();
        let sort = match self.known_head_of(read) {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            // A fraction type: two values of one ratio are one only by
            // their one spelling.
            _ => match self.fraction_sort(reader, of)? {
                Some(sort) if !reader.goal || reader.fractions[sort as usize].one_spelling => {
                    Sort::Fraction(sort)
                }
                _ => return Ok(Ok(Said::Nothing)),
            },
        };
        let mut left = match self.read_number(reader, equality.left, sort)? {
            Ok(left) => left,
            Err(unread) => return Ok(Err(unread)),
        };
        let right = match self.read_number(reader, equality.right, sort)? {
            Ok(right) => right,
            Err(unread) => return Ok(Err(unread)),
        };
        add(&mut left, right, &Integer::from(-1));
        let form = reader.form(left);
        Ok(Ok(Said::Facts(vec![form.negated(), form])))
    }

    /// What a function type says: where its binders are facts, a guarded
    /// fact whose terms are what its result says; to `Empty` from one
    /// fact, that fact's negation, and from one `Equal`, a difference.
    fn guarded_fact(
        &mut self,
        reader: &mut Reader,
        closure: crate::value::Closure,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let mut telescope = self.telescope_of(closure)?;
        let mut guards = Vec::new();
        let mut strict = Vec::new();
        let mut differences = Vec::new();
        for _ in 0..telescope.count() {
            let binder = self.parameter(&telescope)?;
            match self
                .nested(|check| check.proposition(reader, binder))?
                .map(facts_of)
                .map(crossed)
            {
                Ok(Said::Facts(forms)) => guards.extend(forms),
                Ok(Said::Strict(forms)) => strict.extend(forms),
                Ok(Said::Difference(form)) => differences.push(form),
                Ok(_) => return Ok(Ok(Said::Nothing)),
                Err(unread) => return Ok(Err(unread)),
            }
            self.bind(&mut telescope)?;
        }
        // A strict fact is a guard of nothing: its negation alone is read.
        if !strict.is_empty() {
            let result = self.result(&telescope)?;
            let said = match self.nested(|check| check.proposition(reader, result))? {
                Ok(said) => facts_of(said),
                Err(unread) => return Ok(Err(unread)),
            };
            return Ok(Ok(match (said, guards.as_slice(), strict.as_slice()) {
                (Said::Empty, [], [fact]) => reader.negated(fact, true),
                _ => Said::Nothing,
            }));
        }
        // A guarded fact names the integer sort alone.
        if guards
            .iter()
            .any(|guard| reader.reading.problem.of_rationals(guard))
        {
            let result = self.result(&telescope)?;
            let said = match self.nested(|check| check.proposition(reader, result))? {
                Ok(said) => facts_of(said),
                Err(unread) => return Ok(Err(unread)),
            };
            return Ok(Ok(match (said, guards.as_slice()) {
                (Said::Empty, [fact]) => reader.negated(fact, false),
                (Said::Empty, [one, other]) if *other == one.negated() => {
                    Said::Difference(one.clone())
                }
                _ => Said::Nothing,
            }));
        }
        let result = self.result(&telescope)?;
        let said = match self.nested(|check| check.proposition(reader, result))? {
            Ok(said) => crossed(facts_of(said)),
            Err(unread) => return Ok(Err(unread)),
        };
        Ok(Ok(
            match (said, guards.as_slice(), differences.as_slice()) {
                // A negation of a negation of a difference.
                (Said::Empty, [], [difference]) => {
                    Said::Facts(vec![difference.clone(), difference.negated()])
                }
                (_, _, [_, ..]) => Said::Nothing,
                (Said::Empty, [fact], []) => Said::Facts(vec![negation(fact)]),
                (Said::Empty, [one, other], []) if *other == one.negated() => {
                    Said::Difference(one.clone())
                }
                (Said::Empty, [], []) => Said::Empty,
                (Said::Empty, _, []) => Said::Guarded(Guarded {
                    guards,
                    terms: vec![Form::constant(Integer::from(-1))],
                }),
                (Said::Facts(terms), [], []) => Said::Facts(terms),
                // A guarded fact names the integer sort alone.
                (Said::Facts(terms), _, [])
                    if terms
                        .iter()
                        .any(|term| reader.reading.problem.of_rationals(term)) =>
                {
                    Said::Nothing
                }
                (Said::Facts(terms), _, []) => Said::Guarded(Guarded { guards, terms }),
                _ => Said::Nothing,
            },
        ))
    }
}

/// One proposition read two ways as the last of them, what its definition
/// says; any other as it is.
fn crossed(said: Said) -> Said {
    match said {
        Said::Same(mut each) => each.pop().unwrap_or(Said::Nothing),
        other @ (Said::Facts(_)
        | Said::Strict(_)
        | Said::Difference(_)
        | Said::Guarded(_)
        | Said::Empty
        | Said::Holds
        | Said::All(_)
        | Said::Nothing) => other,
    }
}

/// What a record of propositions says, as facts where each field says
/// facts or holds; anything else as it is. A loop over a stack of its
/// own.
// tidy(ends): what a proposition says, a tree it owns
pub(super) fn facts_of(said: Said) -> Said {
    let Said::All(each) = said else {
        return said;
    };
    let mut facts = Vec::new();
    let mut work: Vec<Said> = each.into_iter().rev().collect();
    while let Some(said) = work.pop() {
        match said {
            Said::Facts(forms) => facts.extend(forms),
            Said::Holds => {}
            Said::All(inner) => work.extend(inner.into_iter().rev()),
            other @ (Said::Strict(_)
            | Said::Difference(_)
            | Said::Guarded(_)
            | Said::Empty
            | Said::Same(_)
            | Said::Nothing) => {
                work.push(other);
                work.push(Said::Facts(facts));
                work.reverse();
                return Said::All(work);
            }
        }
    }
    Said::Facts(facts)
}

/// What of `propositions.rs` the layers of the rules above conversion run,
/// and whoever drives the rules cannot: `luminus_rules` does not
/// re-export it. Each method is written once, in the `impl` below.
pub trait PropositionsForRules<'s> {
    /// What one proposition says as a hypothesis of a hole, read alone:
    /// the problem of its facts, with no goal. None where it meets an
    /// unknown of whoever runs the rules.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn read_fact(&mut self, proposition: Value) -> Result<Option<Reading>, Wrong>;
}

impl<'s> PropositionsForRules<'s> for Converting<'_, 's> {
    fn read_fact(&mut self, proposition: Value) -> Result<Option<Reading>, Wrong> {
        let mut reader = Reader::new(None);
        reader.source = Source::Hypothesis(0);
        match self.proposition(&mut reader, proposition)? {
            Ok(said) => reader.say(said),
            Err(Unread) => return Ok(None),
        }
        Ok(Some(reader.reading()))
    }
}
