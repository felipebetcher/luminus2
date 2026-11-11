//! Conversion: whether two values are one, up to computation.
//!
//! It answers equal, different, or stuck on an unknown. The order of work:
//!
//! 1. The same value is equal, and so is a pair found equal before in this
//!    check: O(1).
//! 2. Two calls of one definition are compared as written, arguments
//!    against arguments, with nothing opened and no unknown solved. If
//!    that shows them equal they are. If not, both are opened and compared
//!    with every definition opened from there on, so no part is tried as
//!    written twice: at most twice the work of the opened comparison
//!    (smalltt, `src/Unification.hs`, the states `Rigid`, `Flex`, `Full`).
//! 3. Of two different definitions the one of greater height is opened,
//!    and both at equal heights (Lean, `reducibility_hints` in
//!    `src/kernel/declaration.h`).
//! 4. A side whose head is an unsolved unknown goes to whoever runs the
//!    rules.
//!
//! The pairs found equal are a set, not a union of classes. Under a bound
//! conversion is not transitive in what it finishes, so a closure would
//! make an answer depend on the order of the questions (Lean,
//! `src/kernel/type_checker.h`, the comment on its caches). A pair is kept
//! because a local is never used for two variables and a solved unknown
//! stays solved; a comparison that is given up takes its pairs with it
//! (`Check::rollback`). Another way of comparing than conversion would
//! keep its pairs apart.
//!
//! Time: the nodes of the two values it reads, each pair of values with a
//! node once in a check. Space: one entry for each such pair found equal.
//! Comparing the last arguments of two calls goes on in a loop, so two long
//! chains of constructors cost no nesting.
//!
//! A definition whose body is not written yet does not open: two calls of
//! it are compared by their arguments, and it differs from anything else.
//! `convert_at_last` is the comparison an elaborator makes when a
//! definition ends: two calls of one definition whose opened forms wait on
//! an unknown are compared by their arguments, which may solve it
//! (`language/syntax.md`, Unification). Whoever asks it gives the
//! comparison up when it does not answer equal.
//!
//! Two functions are compared under their binders, two function types
//! binder by binder with the marks, and two `match`es that wait by being
//! one term over environments that agree. Eta, propositions, tokens,
//! arithmetic and the rules of computation are not here yet.

use crate::check::Check;
use crate::run::{Conversion, Run, Wrong};
use crate::value::{Arguments, Closure, Elimination, Environment, Head, Neutral, Value};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// Definitions are opened as needed, and two calls of one definition
    /// are first tried as written.
    Lazy,
    /// Nothing is opened and no unknown solved: equal, or not shown.
    AsWritten,
    /// Every definition is opened.
    Opened,
}

/// What comparing one pair comes to.
enum Next<U> {
    Answer(Conversion<U>),
    /// The answer is that of another pair, with `before` holding too.
    Pair {
        before: Conversion<U>,
        left: Value<U>,
        right: Value<U>,
        mode: Mode,
    },
}

type Answer<T> = Result<T, Wrong>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether two values convert.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn convert(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        self.compare(left, right, Mode::Lazy)
    }

    /// Whether two values convert, where two calls of one definition that
    /// wait on an unknown are compared by their arguments.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn convert_at_last(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        self.state.at_last = true;
        let answer = self.compare(left, right, Mode::Lazy);
        self.state.at_last = false;
        answer
    }

    fn compare(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        self.nested(|check| check.compare_pairs(left, right, mode))
    }

    fn compare_pairs(
        &mut self,
        mut left: Value<R::Unknown>,
        mut right: Value<R::Unknown>,
        mut mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        let mut answer = Conversion::Equal;
        let mut first = None;
        loop {
            self.state.step()?;
            left = self.state.force(&self.run, left)?;
            right = self.state.force(&self.run, right)?;
            if mode == Mode::Opened {
                left = self.state.weak_head(&self.run, left)?;
                right = self.state.weak_head(&self.run, right)?;
            }
            if left == right {
                break;
            }
            let pair = (left.min(right), left.max(right));
            let kept = left.has_node() && right.has_node();
            if kept && self.state.region.equal.get(pair).is_some() {
                break;
            }
            if kept && first.is_none() {
                first = Some(pair);
            }
            match self.compare_heads(left, right, mode)? {
                Next::Answer(found) => {
                    answer = answer.and(found);
                    break;
                }
                Next::Pair {
                    before,
                    left: next_left,
                    right: next_right,
                    mode: next_mode,
                } => {
                    answer = answer.and(before);
                    (left, right, mode) = (next_left, next_right, next_mode);
                }
            }
        }
        if let (Conversion::Equal, Some(pair)) = (answer, first) {
            self.state.region.equal.insert(pair, ());
        }
        Ok(answer)
    }

    fn compare_heads(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Next<R::Unknown>> {
        let flexible = match (self.state.flexible(left), self.state.flexible(right)) {
            (Some(unknown), _) => Some((unknown, left, right)),
            (None, Some(unknown)) => Some((unknown, right, left)),
            (None, None) => None,
        };
        if let Some((unknown, flexible, other)) = flexible {
            if mode == Mode::AsWritten {
                return Ok(Next::Answer(Conversion::Different));
            }
            return Ok(Next::Answer(R::flexible(self, unknown, flexible, other)?));
        }
        let answer = match (left, right) {
            (Value::Sort(left), Value::Sort(right)) => equal_if(left == right),
            (Value::FunctionType(left), Value::FunctionType(right)) => {
                self.compare_function_types(left, right, mode)?
            }
            (Value::Function(left), Value::Function(right)) => {
                self.compare_functions(left, right, mode)?
            }
            (Value::Rigid(left), Value::Rigid(right)) => {
                let (left, right) = (
                    self.state.region.rigids[left.0],
                    self.state.region.rigids[right.0],
                );
                if !self.state.same_global(left.global, right.global) {
                    return Ok(Next::Answer(Conversion::Different));
                }
                match (left.arguments, right.arguments) {
                    (None, None) => Conversion::Equal,
                    (Some(left), Some(right)) => {
                        return self.compare_calls(left, right, mode);
                    }
                    _ => Conversion::Different,
                }
            }
            (Value::Neutral(left), Value::Neutral(right)) => {
                return self.compare_neutrals(left, right, mode);
            }
            (Value::Neutral(neutral), other) | (other, Value::Neutral(neutral)) => {
                let definition = matches!(
                    self.state.region.neutrals[neutral.0].head,
                    Head::Definition { .. }
                );
                if !definition || mode == Mode::AsWritten {
                    return Ok(Next::Answer(Conversion::Different));
                }
                return Ok(match self.opened(neutral)? {
                    Some(opened) => Next::Pair {
                        before: Conversion::Equal,
                        left: opened,
                        right: other,
                        mode,
                    },
                    None => Next::Answer(Conversion::Different),
                });
            }
            _ => Conversion::Different,
        };
        Ok(Next::Answer(answer))
    }

    /// A neutral with its head opened; none where its head does not open.
    fn opened(&mut self, neutral: Neutral<R::Unknown>) -> Result<Option<Value<R::Unknown>>, Wrong> {
        self.state.unfolded(&self.run, neutral)
    }

    fn compare_neutrals(
        &mut self,
        left: Neutral<R::Unknown>,
        right: Neutral<R::Unknown>,
        mode: Mode,
    ) -> Answer<Next<R::Unknown>> {
        let heads = (
            self.state.region.neutrals[left.0].head,
            self.state.region.neutrals[right.0].head,
        );
        let pair = |left, right, mode| Next::Pair {
            before: Conversion::Equal,
            left,
            right,
            mode,
        };
        Ok(match heads {
            (Head::Local(left_local), Head::Local(right_local)) => {
                Next::Answer(if left_local == right_local {
                    self.compare_spines(left, right, mode)?
                } else {
                    Conversion::Different
                })
            }
            (
                Head::Definition {
                    global: left_global,
                    ..
                },
                Head::Definition {
                    global: right_global,
                    ..
                },
            ) => {
                let same = self.state.same_global(left_global, right_global);
                if mode == Mode::AsWritten {
                    return Ok(Next::Answer(if same {
                        self.compare_spines(left, right, mode)?
                    } else {
                        Conversion::Different
                    }));
                }
                if same
                    && mode == Mode::Lazy
                    && self.compare_spines(left, right, Mode::AsWritten)? == Conversion::Equal
                {
                    return Ok(Next::Answer(Conversion::Equal));
                }
                // Of two different definitions the higher is opened, and
                // both at one height; of two calls of one, both.
                let (open_left, open_right) = if same || mode == Mode::Opened {
                    (true, true)
                } else {
                    let left_height = self.state.height(&self.run, left_global);
                    let right_height = self.state.height(&self.run, right_global);
                    (left_height >= right_height, right_height >= left_height)
                };
                let mut left_opened = if open_left { self.opened(left)? } else { None };
                let mut right_opened = if open_right {
                    self.opened(right)?
                } else {
                    None
                };
                if left_opened.is_none() && right_opened.is_none() && !same {
                    // The one chosen does not open: the other may.
                    left_opened = self.opened(left)?;
                    right_opened = self.opened(right)?;
                }
                match (left_opened, right_opened) {
                    (None, None) if same => Next::Answer(self.compare_spines(left, right, mode)?),
                    (None, None) => Next::Answer(Conversion::Different),
                    (Some(left_value), Some(right_value)) if same => {
                        let opened = self.compare(left_value, right_value, Mode::Opened)?;
                        Next::Answer(match opened {
                            Conversion::Stuck(_) if self.state.at_last => {
                                match self.compare_spines(left, right, Mode::Lazy)? {
                                    Conversion::Equal => Conversion::Equal,
                                    _ => opened,
                                }
                            }
                            _ => opened,
                        })
                    }
                    (left_value, right_value) => pair(
                        left_value.unwrap_or(Value::Neutral(left)),
                        right_value.unwrap_or(Value::Neutral(right)),
                        mode,
                    ),
                }
            }
            (Head::Definition { .. }, _) if mode != Mode::AsWritten => match self.opened(left)? {
                Some(opened) => pair(opened, Value::Neutral(right), mode),
                None => Next::Answer(Conversion::Different),
            },
            (_, Head::Definition { .. }) if mode != Mode::AsWritten => match self.opened(right)? {
                Some(opened) => pair(Value::Neutral(left), opened, mode),
                None => Next::Answer(Conversion::Different),
            },
            _ => Next::Answer(Conversion::Different),
        })
    }

    /// Compares what eliminates two neutrals of one head, from the head
    /// outward.
    fn compare_spines(
        &mut self,
        left: Neutral<R::Unknown>,
        right: Neutral<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        if left == right {
            return Ok(Conversion::Equal);
        }
        let (left, right) = (
            self.state.region.neutrals[left.0],
            self.state.region.neutrals[right.0],
        );
        let before = match (left.of, right.of) {
            (None, None) => Conversion::Equal,
            (Some(left), Some(right)) => {
                self.nested(|check| check.compare_spines(left, right, mode))?
            }
            _ => Conversion::Different,
        };
        if before == Conversion::Different {
            return Ok(before);
        }
        let last = match (left.elimination, right.elimination) {
            (None, None) => Conversion::Equal,
            (Some(Elimination::Apply(left)), Some(Elimination::Apply(right))) => {
                self.compare_arguments(left, right, left.count, mode)?
            }
            (Some(Elimination::Match(left)), Some(Elimination::Match(right))) => {
                self.compare_matches(left, right, mode)?
            }
            _ => Conversion::Different,
        };
        Ok(before.and(last))
    }

    /// Compares the first `count` arguments of two runs.
    fn compare_arguments(
        &mut self,
        left: Arguments,
        right: Arguments,
        count: u32,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        if left.count != right.count {
            return Ok(Conversion::Different);
        }
        let mut answer = Conversion::Equal;
        for position in 0..count {
            let [left, right] = self.argument_pair(left, right, position)?;
            answer = answer.and(self.compare(left, right, mode)?);
            if answer == Conversion::Different {
                break;
            }
        }
        Ok(answer)
    }

    fn argument_pair(
        &self,
        left: Arguments,
        right: Arguments,
        position: u32,
    ) -> Answer<[Value<R::Unknown>; 2]> {
        let value = |arguments: Arguments| {
            self.state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)
        };
        Ok([value(left)?, value(right)?])
    }

    /// Compares the arguments of two calls of one rigid member; the last
    /// pair is left to the caller's loop.
    fn compare_calls(
        &mut self,
        left: Arguments,
        right: Arguments,
        mode: Mode,
    ) -> Answer<Next<R::Unknown>> {
        let Some(last) = left.count.checked_sub(1) else {
            return Ok(Next::Answer(equal_if(right.count == 0)));
        };
        let before = self.compare_arguments(left, right, last, mode)?;
        if before == Conversion::Different {
            return Ok(Next::Answer(before));
        }
        let [left, right] = self.argument_pair(left, right, last)?;
        Ok(Next::Pair {
            before,
            left,
            right,
            mode,
        })
    }

    /// Two `match`es that wait are one where they are one term and their
    /// environments agree on what the term can see.
    fn compare_matches(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        if !self.state.same_term(left, right) {
            return Ok(Conversion::Different);
        }
        let mut answer = Conversion::Equal;
        for index in 0..self.state.free_range(&self.run, left) {
            let left = self.state.lookup(left.environment, index)?;
            let right = self.state.lookup(right.environment, index)?;
            answer = answer.and(self.compare(left, right, mode)?);
            if answer == Conversion::Different {
                break;
            }
        }
        Ok(answer)
    }

    fn compare_function_types(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        let (left_kind, count, left_result) = self.state.shape(&self.run, left)?;
        let (right_kind, right_count, right_result) = self.state.shape(&self.run, right)?;
        if left_kind != right_kind || count != right_count {
            return Ok(Conversion::Different);
        }
        let left_frame = self.state.region.frame(left.environment, count);
        let right_frame = self.state.region.frame(right.environment, count);
        let inside = |frame, visible: usize| Environment {
            frame: Some(frame),
            visible: visible as u32,
        };
        let mut answer = Conversion::Equal;
        for position in 0..count {
            let left_binder = self.state.binder(&self.run, left, position)?;
            let right_binder = self.state.binder(&self.run, right, position)?;
            if left_binder.mark != right_binder.mark {
                return Ok(Conversion::Different);
            }
            let left_type = self.state.evaluate(
                &self.run,
                left.instance,
                left_binder.type_,
                inside(left_frame, position),
            )?;
            let right_type = self.state.evaluate(
                &self.run,
                right.instance,
                right_binder.type_,
                inside(right_frame, position),
            )?;
            answer = answer.and(self.compare(left_type, right_type, mode)?);
            if answer == Conversion::Different {
                return Ok(answer);
            }
            let local = self.state.region.local(left_type);
            for frame in [left_frame, right_frame] {
                let start = self.state.region.frames[frame.0].start;
                self.state.region.give(start + position as u32, local);
            }
        }
        let left_result = self.state.evaluate(
            &self.run,
            left.instance,
            left_result,
            inside(left_frame, count),
        )?;
        let right_result = self.state.evaluate(
            &self.run,
            right.instance,
            right_result,
            inside(right_frame, count),
        )?;
        Ok(answer.and(self.compare(left_result, right_result, mode)?))
    }

    /// Two functions of one type are one where their bodies are, under the
    /// same variables.
    fn compare_functions(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        let (_, count, left_body) = self.state.shape(&self.run, left)?;
        let (_, right_count, right_body) = self.state.shape(&self.run, right)?;
        if count != right_count {
            return Ok(Conversion::Different);
        }
        let left_frame = self.state.region.frame(left.environment, count);
        let right_frame = self.state.region.frame(right.environment, count);
        for position in 0..count {
            let binder = self.state.binder(&self.run, left, position)?;
            let type_ = self.state.evaluate(
                &self.run,
                left.instance,
                binder.type_,
                Environment {
                    frame: Some(left_frame),
                    visible: position as u32,
                },
            )?;
            let local = self.state.region.local(type_);
            for frame in [left_frame, right_frame] {
                let start = self.state.region.frames[frame.0].start;
                self.state.region.give(start + position as u32, local);
            }
        }
        let inside = |frame| Environment {
            frame: Some(frame),
            visible: count as u32,
        };
        let left_body =
            self.state
                .evaluate(&self.run, left.instance, left_body, inside(left_frame))?;
        let right_body =
            self.state
                .evaluate(&self.run, right.instance, right_body, inside(right_frame))?;
        self.compare(left_body, right_body, mode)
    }
}

fn equal_if<U>(equal: bool) -> Conversion<U> {
    if equal {
        Conversion::Equal
    } else {
        Conversion::Different
    }
}
