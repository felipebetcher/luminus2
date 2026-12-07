//! A value that waits against one that does not: the first opened where
//! it opens, and eta where it does not.
//!
//! **Eta** (`language/theory.md`, Conversion and equality) stands where
//! the answer would otherwise be that the two differ, so it costs nothing
//! to a comparison that succeeds without it:
//!
//! - a function against a value that waits: both at new variables;
//! - a constructor of a `type` of one constructor, or a tuple, against a
//!   value that waits: field by field against the projections of that
//!   value, once the type of the value is seen to be the record of the
//!   constructor or a tuple type of as many fields (the guard of Lean's
//!   `try_eta_struct_core`, `src/kernel/type_checker.cpp`; Rocq expands
//!   the same pair, `eta_expand_ind_stack` in `kernel/conversion.ml`).
//!   Unlike Lean, a record that mentions itself has this rule too: it
//!   descends the constructor, so it ends;
//! - two values that wait and differ: equal where their type has one
//!   value, a record all of whose fields have one value, or a function
//!   type into one (Lean's `is_unit_like`, there; Agda's
//!   `isSingletonRecordModuloRelevance`). A record met again inside its
//!   own fields is not counted as having one value, which ends the test.
//!
//! Time: one turn for each field or binder eta compares, beside the type
//! of the value that waits (`type_of_waiting.rs`).
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::comparison::machine::Answer;
use crate::comparison::stack::Cursor;
use crate::comparison::stack::Mode;
use crate::comparison::stack::Rest;
use crate::comparison::stack::Step;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::Difference;
use crate::layer::Converting;
use crate::rules_only::EqualityForRules;
use crate::rules_only::HeldForRules;
use crate::rules_only::OpenedForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::{Arguments, Closure, Value};
use luminus_rules_block_in_work::run::Wrong;
use luminus_values::value::ValueForm;

/// A side of two values that wait, opened for their comparison
/// (`Check::side_opened`).
#[derive(Clone, Copy)]
pub(super) enum Opened {
    /// Opened to this value.
    To(Value),
    /// A `match` that waits, compared as it stands (`waiting_match`).
    Waits,
    /// Nothing opens it.
    Not,
}

impl Opened {
    pub(super) fn value(self) -> Option<Value> {
        match self {
            Self::To(value) => Some(value),
            Self::Waits | Self::Not => None,
        }
    }
}

pub(super) struct EtaRest<A> {
    fields: Arguments,
    /// The fields compared before the last, which is a pair of the turn.
    cursor: Cursor,
    pub(super) waiting: Value,
    mode: Mode,
    pub(super) answer: Conversion<A>,
}

impl<'s> Converting<'_, 's> {
    /// A side of two values that wait, opened (`opened_side`), but a
    /// `match` that waits, which stays as it stands: its test is the
    /// weak head that opens it otherwise.
    pub(super) fn side_opened(&mut self, value: Value, mode: Mode) -> Answer<Opened> {
        if self.outermost_case(value).is_some() {
            let (head, waits) = self.compared_head(value)?;
            return Ok(if waits {
                Opened::Waits
            } else if head == value {
                Opened::Not
            } else {
                Opened::To(head)
            });
        }
        Ok(match self.opened_side(value, mode)? {
            Some(opened) => Opened::To(opened),
            None => Opened::Not,
        })
    }

    /// Two values that wait and that neither opens, once compared as
    /// written.
    pub(super) fn unopened_ends<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
        written: Conversion<A>,
    ) -> Answer<Step<A>> {
        // A cast that waits between two function types is a function up
        // to eta: both are called on new variables, where the cast
        // computes.
        if written.differs() {
            let between = match self.cast_to_function(left)? {
                Some(to) => Some(to),
                None => self.cast_to_function(right)?,
            };
            if let Some(to) = between {
                let mut telescope = self.telescope_of(to)?;
                let count = telescope.count();
                let given = self.machine.values().reserve(count as usize);
                for position in 0..count {
                    let variable = self.bind(&mut telescope)?;
                    self.machine.values().give(given, position, variable);
                }
                return Ok(Step::Pair {
                    before: Conversion::Equal,
                    left: self.machine.applied(self.writer, left, given)?,
                    right: self.machine.applied(self.writer, right, given)?,
                    mode,
                    keeps: false,
                });
            }
        }
        Ok(Step::Answer(self.unless_one_value(written, left)?))
    }

    /// A value that waits against one that does not: the first is opened
    /// where it opens, and eta answers where it does not. `right` says
    /// the value that waits is the right one of the pair asked.
    pub(super) fn compare_with_waiting<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        waiting: Value,
        other: Value,
        mode: Mode,
        right: bool,
    ) -> Answer<Step<A>> {
        if mode == Mode::AsWritten {
            return Ok(Step::Answer(self.different()));
        }
        match self.compare_with_waiting_by_eta(rests, waiting, other, mode, right)? {
            // A proof that waits, as a `match` does, against one that is
            // written.
            Step::Answer(written @ Conversion::Apart(_)) => {
                Ok(Step::Answer(self.unless_one_value(written, waiting)?))
            }
            step @ (Step::Answer(_) | Step::Pair { .. } | Step::Ask { .. }) => Ok(step),
        }
    }

    fn compare_with_waiting_by_eta<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        waiting: Value,
        other: Value,
        mode: Mode,
        right: bool,
    ) -> Answer<Step<A>> {
        // Nothing is tried as written against a value that does not
        // wait, so the one that waits is opened to its weak head at
        // once: a step at a time would run each level of its spine
        // again at every step of the head (`luminus_values`, `opening.rs`,
        // `towards_weak_head`).
        let mut opened = self.weak_head(waiting)?;
        // A held definition opens against a value that does not wait,
        // whatever its arguments, but a number, where it is an atom.
        if opened == waiting
            && let Some(neutral) = waiting.as_it_stands().neutral()
            && !self.is_arithmetic(other)
            && let Some(step) = self.held_step(neutral, true)?
        {
            opened = step;
        }
        if opened != waiting {
            let (left, right) = if right {
                (other, opened)
            } else {
                (opened, other)
            };
            return Ok(Step::Pair {
                before: Conversion::Equal,
                left,
                right,
                mode,
                keeps: true,
            });
        }
        let fields = match other.as_it_stands() {
            ValueForm::Function(function) => {
                return self.compare_with_function(waiting, function, mode);
            }
            ValueForm::Tuple(tuple) => {
                let fields = self.machine.region()[tuple].fields();
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Step::Answer(self.different()));
                };
                if record.constructor.is_some() || record.fields() != fields.count() {
                    return Ok(Step::Answer(self.different()));
                }
                fields
            }
            ValueForm::Rigid(rigid) => {
                let rigid = self.machine.region()[rigid];
                // An equality against a type that waits: what it stands
                // for, where that is a type of its own.
                if let Some(equality) = self.equality_of(rigid) {
                    return Ok(match self.row(equality)? {
                        Some(crate::types::equality::Row::Type(type_)) => {
                            let (left, right) = if right {
                                (type_, waiting)
                            } else {
                                (waiting, type_)
                            };
                            Step::Pair {
                                before: Conversion::Equal,
                                left,
                                right,
                                mode,
                                keeps: false,
                            }
                        }
                        _ => Step::Answer(self.different()),
                    });
                }
                // A member applied that is no constructor is no record.
                return Ok(Step::Answer(self.different()));
            }
            ValueForm::Constructed(constructed) => {
                let node = self.machine.region()[constructed];
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Step::Answer(self.different()));
                };
                let same = record.constructor.is_some_and(|constructor| {
                    self.machine
                        .same_global(constructor.global(), node.global())
                });
                if !same || node.fields().count() != record.fields() {
                    return Ok(Step::Answer(self.different()));
                }
                node.fields()
            }
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::TupleType(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return Ok(Step::Answer(self.different())),
        };
        // Each field against that field of the value that waits; the last
        // pair is the next pair of the turn.
        let count = fields.count();
        let Some(before_last) = count.checked_sub(1) else {
            return Ok(Step::Answer(Conversion::Equal));
        };
        let rest = EtaRest {
            fields,
            cursor: Cursor::new(before_last),
            waiting,
            mode,
            answer: Conversion::Equal,
        };
        self.eta_next(rests, rest)
    }

    pub(super) fn eta_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: EtaRest<A>,
    ) -> Answer<Step<A>> {
        let field_pair = |check: &mut Self, rest: &EtaRest<A>, field: u32| -> Answer<[Value; 2]> {
            let written = check
                .machine
                .region()
                .argument(rest.fields, field)
                .ok_or(Wrong::malformed())?;
            let projected = check.machine.project(check.writer, rest.waiting, field)?;
            Ok([written, projected])
        };
        if let Some(field) = rest.cursor.next() {
            let [left, right] = field_pair(self, &rest, field)?;
            let mode = rest.mode;
            rests.push(Rest::Eta(rest));
            return Ok(Step::Ask {
                left,
                right,
                mode,
                fit: false,
            });
        }
        let [left, right] = field_pair(self, &rest, rest.cursor.count)?;
        Ok(Step::Pair {
            before: rest.answer,
            left,
            right,
            mode: rest.mode,
            keeps: false,
        })
    }

    /// Eta of functions: a function and a value that waits are one where
    /// the body and the value at the same new variables are.
    fn compare_with_function<A: Difference>(
        &mut self,
        waiting: Value,
        function: Closure,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let mut telescope = self.telescope_of(function)?;
        let count = telescope.count();
        let given = self.machine.values().reserve(count as usize);
        for position in 0..count {
            let variable = self.bind(&mut telescope)?;
            self.machine.values().give(given, position, variable);
        }
        let body = self.result(&telescope)?;
        let applied = self.machine.applied(self.writer, waiting, given)?;
        Ok(Step::Pair {
            before: Conversion::Equal,
            left: body,
            right: applied,
            mode,
            keeps: false,
        })
    }
}
