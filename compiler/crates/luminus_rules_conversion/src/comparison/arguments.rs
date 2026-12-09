//! Several pairs compared as a telescope, each once those before it hold
//! or are blocked (`machine.rs`, The machine): the arguments of two
//! calls, the binders of two function types, the fields of two tuples.
//!
//! Two functions are compared under their binders, two function types
//! and two tuple types binder by binder with the marks, two tuples field
//! by field. Arithmetic and the rules of computation are not here yet.
//!
//! Time: one turn for each pair, beside what its comparison reads; a
//! rest on the stack of the machine while the pairs after it are asked.

use crate::comparison::machine::Answer;
use crate::comparison::readings::Trial;
use crate::comparison::stack::Cursor;
use crate::comparison::stack::Mode;
use crate::comparison::stack::Rest;
use crate::comparison::stack::Step;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::Difference;
use crate::layer::Converting;
use crate::rules_only::KindsForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::{Arguments, Closure, Environment, Value};
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::{Kinded, Term};
use luminus_values::value::ValueForm;

/// What is done once the arguments of two runs are compared.
pub(super) enum ArgumentsThen {
    /// Their answer is the answer.
    Answer,
    /// The pair at this place is the next pair of the turn.
    Last(u32),
    /// The two mentions they are given to are one beside them; what
    /// was tried is given up where they differ.
    Mentions {
        left: crate::value::RigidNode,
        right: crate::value::RigidNode,
        fit: bool,
        trial: Trial,
    },
}

pub(super) struct ArgumentsRest<A> {
    left: Arguments,
    right: Arguments,
    cursor: Cursor,
    mode: Mode,
    skipped: Option<u32>,
    pub(super) answer: Conversion<A>,
    then: ArgumentsThen,
}

pub(super) struct BindersRest<A> {
    pub(super) left: crate::value::ClosureNode,
    pub(super) right: crate::value::ClosureNode,
    pub(super) count: usize,
    /// The binder in work, or `count` once the results are.
    pub(super) position: usize,
    pub(super) frames: [crate::value::Frame; 2],
    results: [Option<Term>; 2],
    /// The type of the binder in work, on the left.
    pub(super) type_: Value,
    mode: Mode,
    fit: bool,
    /// The kinds are compared after the parts.
    kinds_after: bool,
    pub(super) answer: Conversion<A>,
}

pub(super) struct TelescopesRest<A> {
    pub(super) left: crate::types::telescope::Telescope,
    pub(super) right: crate::types::telescope::Telescope,
    results: bool,
    /// The type of the binder in work, on the left; none once the
    /// results are in work.
    pub(super) parameter: Option<Value>,
    mode: Mode,
    pub(super) answer: Conversion<A>,
}

impl<'s> Converting<'_, 's> {
    /// Compares the first `count` arguments of two runs, but those at
    /// the positions `skipped` says are declared of a proposition: a
    /// proof given there is never computed. `then` says what comes of
    /// their answer.
    #[expect(
        clippy::too_many_arguments,
        reason = "the two runs, how they are compared and what comes after"
    )]
    pub(super) fn arguments_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Arguments,
        right: Arguments,
        count: u32,
        mode: Mode,
        skipped: Option<u32>,
        then: ArgumentsThen,
    ) -> Answer<Step<A>> {
        let mut rest = ArgumentsRest {
            left,
            right,
            cursor: Cursor::new(count),
            mode,
            skipped,
            answer: Conversion::Equal,
            then,
        };
        if left.count() != right.count() {
            rest.answer = self.different();
            return self.arguments_end(rest);
        }
        self.arguments_next(rests, rest)
    }

    pub(super) fn arguments_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: ArgumentsRest<A>,
    ) -> Answer<Step<A>> {
        while let Some(position) = rest.cursor.next() {
            let [left, right] = self.argument_pair(rest.left, rest.right, position)?;
            if self.skips(rest.skipped, position, [left, right]) {
                continue;
            }
            let mode = rest.mode;
            rests.push(Rest::Arguments(rest));
            return Ok(Step::Ask {
                left,
                right,
                mode,
                fit: false,
            });
        }
        self.arguments_end(rest)
    }

    pub(super) fn arguments_end<A: Difference>(
        &mut self,
        rest: ArgumentsRest<A>,
    ) -> Answer<Step<A>> {
        let mut answer = rest.answer;
        match rest.then {
            ArgumentsThen::Answer => Ok(Step::Answer(answer)),
            ArgumentsThen::Last(last) => {
                if answer.ends() {
                    return Ok(Step::Answer(answer));
                }
                let [left, right] = self.argument_pair(rest.left, rest.right, last)?;
                if self.skips(rest.skipped, last, [left, right]) {
                    return Ok(Step::Answer(answer));
                }
                Ok(Step::Pair {
                    before: answer,
                    left,
                    right,
                    mode: rest.mode,
                    keeps: false,
                })
            }
            ArgumentsThen::Mentions {
                left,
                right,
                fit,
                trial,
            } => {
                // The two mentions are one beside their arguments: where
                // those are blocked, the answer is once they are solved.
                if !answer.differs() && !self.rigids_one(left, right, fit)? {
                    answer = self.different();
                }
                if answer.differs() {
                    self.give_up(trial);
                }
                Ok(Step::Answer(answer))
            }
        }
    }

    /// Compares the arguments of two calls of one rigid member; the last
    /// pair is the next pair of the turn.
    pub(super) fn compare_calls<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Arguments,
        right: Arguments,
        mode: Mode,
        skipped: Option<u32>,
    ) -> Answer<Step<A>> {
        let Some(last) = left.count().checked_sub(1) else {
            return Ok(Step::Answer(self.equal_if(right.count() == 0)));
        };
        self.arguments_begin(
            rests,
            left,
            right,
            last,
            mode,
            skipped,
            ArgumentsThen::Last(last),
        )
    }

    /// Two function types, or two tuple types: the same kind and count,
    /// each binder's mark and type under the same variables, then the
    /// results where they have one.
    pub(super) fn binders_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Closure,
        right: Closure,
        mode: Mode,
        fit: bool,
    ) -> Answer<Step<A>> {
        let (left, right) = (self.machine.region()[left], self.machine.region()[right]);
        let (left_kind, count, left_result) = self.machine.shape(self.writer, left)?;
        let (right_kind, right_count, right_result) = self.machine.shape(self.writer, right)?;
        if count != right_count {
            return Ok(Step::Answer(self.different()));
        }
        // Two kinds that are stated, or that one unknown stands for,
        // are compared as they stand. Otherwise the parts are compared
        // first: a kind that waits may wait on what they solve.
        let kinds_after = match (left_kind, right_kind) {
            (Kinded::Is(left), Kinded::Is(right)) if left != right => {
                return Ok(Step::Answer(self.different()));
            }
            (left, right) => left != right,
        };
        let frames = [
            self.machine.values().frame(left.environment(), count),
            self.machine.values().frame(right.environment(), count),
        ];
        let rest = BindersRest {
            left,
            right,
            count,
            position: 0,
            frames,
            results: [left_result, right_result],
            type_: Value::sort(None),
            mode,
            fit,
            kinds_after,
            answer: Conversion::Equal,
        };
        self.binders_next(rests, rest)
    }

    /// The environment of a binder or of the result of one of two
    /// function types or tuple types: `visible` values of its frame.
    fn binders_inside<A>(&self, rest: &BindersRest<A>, side: usize, visible: usize) -> Environment {
        // Of two frames that are one, the left one's environment.
        let side = if rest.frames[side] == rest.frames[0] {
            0
        } else {
            side
        };
        let outside = [rest.left.environment(), rest.right.environment()][side];
        Environment::of(outside, rest.frames[side], visible as u32)
    }

    pub(super) fn binders_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: BindersRest<A>,
    ) -> Answer<Step<A>> {
        if rest.position < rest.count {
            let mut types = [Value::sort(None); 2];
            for (side, closure) in [rest.left, rest.right].into_iter().enumerate() {
                let binder = self.machine.binder(self.writer, closure, rest.position)?;
                let inside = self.binders_inside(&rest, side, rest.position);
                types[side] =
                    self.machine
                        .evaluate(self.writer, closure.instance(), binder.type_, inside)?;
            }
            rest.type_ = types[0];
            let mode = rest.mode;
            rests.push(Rest::Binders(rest));
            return Ok(Step::Ask {
                left: types[0],
                right: types[1],
                mode,
                fit: false,
            });
        }
        let [left_result, right_result] = match rest.results {
            [Some(left_result), Some(right_result)] => [left_result, right_result],
            [None, None] => return self.binders_end(rest),
            _ => {
                rest.answer = self.different();
                return self.binders_end(rest);
            }
        };
        let mut results = [Value::sort(None); 2];
        for (side, (closure, result)) in [(rest.left, left_result), (rest.right, right_result)]
            .into_iter()
            .enumerate()
        {
            let inside = self.binders_inside(&rest, side, rest.count);
            results[side] =
                self.machine
                    .evaluate(self.writer, closure.instance(), result, inside)?;
        }
        let (mode, fit) = (rest.mode, rest.fit);
        rests.push(Rest::Binders(rest));
        Ok(Step::Ask {
            left: results[0],
            right: results[1],
            mode,
            fit,
        })
    }

    /// The kinds of two function types, once their parts are compared.
    pub(super) fn binders_end<A: Difference>(&mut self, rest: BindersRest<A>) -> Answer<Step<A>> {
        if !rest.kinds_after || rest.answer.ends() {
            return Ok(Step::Answer(rest.answer));
        }
        let (left, right) = (self.kind_read(rest.left), self.kind_read(rest.right));
        let next = self.kinds_one(left, right)?;
        Ok(Step::Answer(self.and(rest.answer, next)))
    }

    /// Two functions of one type are one where their bodies are, under the
    /// same variables.
    pub(super) fn compare_functions<A: Difference>(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let (left, right) = (self.machine.region()[left], self.machine.region()[right]);
        let (_, count, Some(left_body)) = self.machine.shape(self.writer, left)? else {
            return Err(Wrong::malformed());
        };
        let (_, right_count, Some(right_body)) = self.machine.shape(self.writer, right)? else {
            return Err(Wrong::malformed());
        };
        if count != right_count {
            return Ok(Step::Answer(self.different()));
        }
        let left_frame = self.machine.values().frame(left.environment(), count);
        let right_frame = self.machine.values().frame(right.environment(), count);
        for position in 0..count {
            let binder = self.machine.binder(self.writer, left, position)?;
            let type_ = self.machine.evaluate(
                self.writer,
                left.instance(),
                binder.type_,
                Environment::of(left.environment(), left_frame, position as u32),
            )?;
            let local = self.machine.values().local(type_);
            for frame in [left_frame, right_frame] {
                self.machine
                    .values()
                    .give_in_frame(frame, position as u32, local);
            }
        }
        let left_body = self.machine.evaluate(
            self.writer,
            left.instance(),
            left_body,
            Environment::of(left.environment(), left_frame, count as u32),
        )?;
        let right_body = self.machine.evaluate(
            self.writer,
            right.instance(),
            right_body,
            Environment::of(right.environment(), right_frame, count as u32),
        )?;
        Ok(Step::Ask {
            left: left_body,
            right: right_body,
            mode,
            fit: false,
        })
    }

    /// Two telescopes, binder by binder with their marks under the same
    /// variables, and their kinds and results where `results` says.
    pub(super) fn telescopes_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: crate::types::telescope::Telescope,
        right: crate::types::telescope::Telescope,
        results: bool,
        mode: Mode,
    ) -> Answer<Step<A>> {
        if left.count() - left.given() != right.count() - right.given() {
            return Ok(Step::Answer(self.different()));
        }
        let mut answer = Conversion::Equal;
        if results {
            let (one, other) = (self.telescope_kind(&left), self.telescope_kind(&right));
            answer = self.kinds_one(one, other)?;
            if answer.ends() {
                return Ok(Step::Answer(answer));
            }
        }
        let rest = TelescopesRest {
            left,
            right,
            results,
            parameter: None,
            mode,
            answer,
        };
        self.telescopes_next(rests, rest)
    }

    pub(super) fn telescopes_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: TelescopesRest<A>,
    ) -> Answer<Step<A>> {
        let (one, other) = if rest.left.given() < rest.left.count() {
            let pair = (self.parameter(&rest.left)?, self.parameter(&rest.right)?);
            rest.parameter = Some(pair.0);
            pair
        } else if rest.results {
            // The results: what answers them is the answer.
            rest.parameter = None;
            (self.result(&rest.left)?, self.result(&rest.right)?)
        } else {
            return Ok(Step::Answer(rest.answer));
        };
        let mode = rest.mode;
        rests.push(Rest::Telescopes(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    /// The binders of a type that is read as a function type: a function
    /// type, or a row type.
    pub(super) fn binders_of(
        &mut self,
        type_: Value,
    ) -> Answer<Option<crate::types::telescope::Telescope>> {
        Ok(match type_.as_it_stands_or_fault()? {
            ValueForm::FunctionType(closure) => Some(self.telescope_of(closure)?),
            // The tuple type of the indices of a `type` is no function type.
            ValueForm::Over(over) if self.machine.region()[over].indices().is_none() => {
                Some(self.over_telescope(over)?)
            }
            ValueForm::Sort(..)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => None,
        })
    }

    fn argument_pair(
        &self,
        left: Arguments,
        right: Arguments,
        position: u32,
    ) -> Answer<[Value; 2]> {
        let value = |arguments: Arguments| {
            self.machine
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())
        };
        Ok([value(left)?, value(right)?])
    }
}
