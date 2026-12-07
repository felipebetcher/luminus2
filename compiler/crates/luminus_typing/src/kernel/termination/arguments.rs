//! What an argument of a call is of the parameters of the body in work
//! (`Passed`): a piece of one, the parameter itself, what a turn that
//! waits gives, what a turn of a server loop gives, or nothing the rule
//! sees; and whether the call goes down by the lists of measures
//! (`goes_down`).
//!
//! Time: O(the depth of the piece) for each argument; O(the shorter list)
//! to check a call.

use crate::kernel::layer::Typing;
use crate::value::{Elimination, Local, Neutral, Value};
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::MentionsForRules;
use luminus_conversion::rules_only::QuestionsForRules;
use luminus_conversion::rules_only::TelescopeForRules;
use luminus_terms::Measure;
use luminus_work::layer::HoldsWork;
use luminus_work::layer::Nesting;
use luminus_work::run::Wrong;

/// What an argument of a call is of the parameters of the definition
/// whose body holds the call.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Passed {
    /// Nothing the rule sees.
    Other,
    /// The parameter of that position itself.
    Same(u32),
    /// A piece of the parameter of that position.
    Piece(u32),
    /// A wait (`Known::Waited`) made of the parameter of that position,
    /// over signals that name no parameter: what a turn that waits gives
    /// at the `Obligations` it carries (`join.rs`).
    Waited(u32),
    /// What a turn that made progress gives (`Known::Progressed`) at the
    /// parameter of that position, an `Effects` whose trace at the head of
    /// the turn is the one `progressed` was given: what a turn of a server
    /// loop gives at the `Effects` it carries (`join.rs`).
    Progressed(u32),
}

impl<'s> Typing<'s> {
    /// What a value is of `parameters`. O(the depth of the piece).
    // tidy(as_it_stands): read where the open entries of the statement are filled
    // (`take_mentions`), where the reading cannot wait
    pub(super) fn passed(
        &mut self,
        mut value: Value,
        parameters: &[Local],
    ) -> Result<Passed, Wrong> {
        // Whether the value is below what the walk stands at, and
        // whether it is so only if what the walk stands at is a piece:
        // it was reached by applying it.
        let (mut strict, mut applied) = (false, false);
        loop {
            self.state_mut().step()?;
            value = self.evaluating(|machine, work| machine.force(work, value))?;
            match value {
                Value::Local(local) => {
                    if let Some(position) = parameters.iter().position(|own| *own == local) {
                        let position = position as u32;
                        return Ok(match (applied, strict) {
                            (true, _) => Passed::Other,
                            (false, true) => Passed::Piece(position),
                            (false, false) => Passed::Same(position),
                        });
                    }
                    if let Some(from) = self.state().region()[local].origin().taken_from() {
                        (strict, applied) = (true, false);
                        value = from;
                    } else if let Some(bound) = self.state_mut().opened_local(local) {
                        value = bound;
                    } else if let Some(at) = self
                        .recursion
                        .stands_for
                        .iter()
                        .rposition(|(parameter, _)| *parameter == local)
                    {
                        // A parameter of a label, or of a join point its
                        // function does not call, is the least of what the
                        // calls of it gave it.
                        let given = self.recursion.stands_for[at].1.clone();
                        let mut least = None;
                        for value in given {
                            let passed = self.nested(|check| check.passed(value, parameters))?;
                            least = Some(match (least, passed) {
                                (None, passed) => passed,
                                (Some(Passed::Piece(one)), Passed::Piece(other))
                                    if one == other =>
                                {
                                    Passed::Piece(one)
                                }
                                (
                                    Some(Passed::Piece(one) | Passed::Same(one)),
                                    Passed::Piece(other) | Passed::Same(other),
                                ) if one == other => Passed::Same(one),
                                _ => Passed::Other,
                            });
                        }
                        return Ok(match (least.unwrap_or(Passed::Other), applied, strict) {
                            (_, true, _) | (Passed::Other, _, _) => Passed::Other,
                            (Passed::Same(position) | Passed::Piece(position), false, true) => {
                                Passed::Piece(position)
                            }
                            (Passed::Waited(_) | Passed::Progressed(_), false, true) => {
                                Passed::Other
                            }
                            (passed, false, false) => passed,
                        });
                    } else {
                        return Ok(Passed::Other);
                    }
                }
                Value::Neutral(neutral) => {
                    if let Some(opened) =
                        self.evaluating(|machine, work| machine.unfolded(work, neutral))?
                    {
                        value = opened;
                    } else if let Some(cast) = self.cast_of(neutral) {
                        // A turn of a server loop gives its `Effects` cast
                        // as a path gives a token of its head: what
                        // `progressed` says of the trace holds of the
                        // value cast. Nothing else is read through a cast.
                        return self.progressed_cast(cast, parameters);
                    } else if let Some((local, projected)) = self.made_of(neutral) {
                        if projected {
                            (strict, applied) = (true, false);
                        } else {
                            applied = true;
                        }
                        value = Value::Local(local);
                    } else {
                        return Ok(Passed::Other);
                    }
                }
                Value::Rigid(_) => {
                    let read = self.converting().weak_head(value)?.as_it_stands();
                    return match self
                        .converting()
                        .known_member_of(read)?
                        .map(|(known, _, given)| (known, given))
                    {
                        Some((luminus_terms::Known::Waited { .. }, _)) => {
                            self.waited_of(value, parameters)
                        }
                        Some((luminus_terms::Known::Progressed, arguments)) => {
                            self.progressed_of(&arguments, parameters)
                        }
                        _ => Ok(Passed::Other),
                    };
                }
                Value::Sort(..)
                | Value::Constructed(_)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(Passed::Other),
            }
        }
    }

    /// What a value applied to the known `waited` is of `parameters`:
    /// `Waited` where its `Obligations` is a parameter itself and its
    /// signals, its first argument, mention none of them, so the loop
    /// waits on a set it named at its entry; `Other` for any other value.
    /// O(the binders of `waited` and the walk of the signals).
    // tidy(as_it_stands): the declared type of the member `known_member` found, read where the open
    // entries of the statement are filled (`take_mentions`) and the reading cannot wait: a member
    // that plays a role is declared before it is mentioned
    fn waited_of(&mut self, value: Value, parameters: &[Local]) -> Result<Passed, Wrong> {
        let read = self.converting().weak_head(value)?.as_it_stands();
        let Some((luminus_terms::Known::Waited { .. }, global, arguments)) =
            self.converting().known_member_of(read)?
        else {
            return Ok(Passed::Other);
        };
        let type_ = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        let Some(closure) = self
            .converting()
            .weak_head(type_)?
            .as_it_stands()
            .function_type()
        else {
            return Ok(Passed::Other);
        };
        let mut telescope = self.converting().telescope_of(closure)?;
        let mut obligations = None;
        while telescope.given() < telescope.count() {
            let position = telescope.given() as usize;
            let binder = self.converting().parameter(&telescope)?;
            let read = self.converting().weak_head(binder)?.as_it_stands();
            if let Some((luminus_terms::Known::Obligations { .. }, _, _)) =
                self.converting().known_member_of(read)?
            {
                obligations = Some(position);
                break;
            }
            let argument = *arguments.get(position).ok_or(Wrong::malformed())?;
            self.converting().give(&mut telescope, argument)?;
        }
        let (Some(obligations), Some(&signals)) = (obligations, arguments.first()) else {
            return Ok(Passed::Other);
        };
        let given = *arguments.get(obligations).ok_or(Wrong::malformed())?;
        let Passed::Same(position) = self.nested(|check| check.passed(given, parameters))? else {
            return Ok(Passed::Other);
        };
        let mut sought = |met: luminus_conversion::mentions::Met| matches!(met, luminus_conversion::mentions::Met::Local(local) if parameters.contains(&local));
        let mut walk = luminus_conversion::mentions::Walk::new(&mut sought);
        if self.converting().mentions(&mut walk, signals, false)?
            != luminus_conversion::mentions::Mentions::No
        {
            return Ok(Passed::Other);
        }
        Ok(Passed::Waited(position))
    }

    /// What the known `progressed` applied to `arguments` is of
    /// `parameters`: `Progressed` of the first parameter of a type of the
    /// known `Effects` whose trace converts with its first argument, the
    /// trace at the head of the turn; `Other` where none does. The type of
    /// `progressed` says that the `Effects` it gives back has that trace
    /// with what the turn did in front, and that the turn made progress.
    /// O(the parameters, and a conversion for each `Effects`).
    // tidy(as_it_stands): read where the open entries of the statement are filled
    // (`take_mentions`), where the reading cannot wait
    fn progressed_of(
        &mut self,
        arguments: &[Value],
        parameters: &[Local],
    ) -> Result<Passed, Wrong> {
        let Some(&done) = arguments.first() else {
            return Ok(Passed::Other);
        };
        for (position, &parameter) in parameters.iter().enumerate() {
            let type_ = self.local_type(parameter);
            let read = self.converting().weak_head(type_)?.as_it_stands();
            let Some((luminus_terms::Known::Effects, _, given)) =
                self.converting().known_member_of(read)?
            else {
                continue;
            };
            let [trace] = given[..] else {
                continue;
            };
            if self.converting().converts_as_it_stands(done, trace)? {
                return Ok(Passed::Progressed(position as u32));
            }
        }
        Ok(Passed::Other)
    }

    /// The value a cast with nothing applied to it sees at another type.
    fn cast_of(&self, neutral: Neutral) -> Option<Value> {
        let node = self.state().region()[neutral];
        let (Some(cast), None, None) = (node.head().cast(), node.of(), node.elimination()) else {
            return None;
        };
        Some(self.state().region()[cast].value())
    }

    /// What a value under casts is of `parameters` where it is the known
    /// `progressed` applied (`progressed_of`); `Other` for any other.
    /// O(the casts, and `progressed_of`).
    // tidy(as_it_stands): read where the open entries of the statement are filled
    // (`take_mentions`), where the reading cannot wait
    fn progressed_cast(&mut self, mut value: Value, parameters: &[Local]) -> Result<Passed, Wrong> {
        loop {
            self.state_mut().step()?;
            value = self.evaluating(|machine, work| machine.force(work, value))?;
            match value {
                Value::Neutral(neutral) => match self.cast_of(neutral) {
                    Some(cast) => value = cast,
                    None => return Ok(Passed::Other),
                },
                Value::Rigid(_) => {
                    let read = self.converting().weak_head(value)?.as_it_stands();
                    return match self
                        .converting()
                        .known_member_of(read)?
                        .map(|(known, _, given)| (known, given))
                    {
                        Some((luminus_terms::Known::Progressed, arguments)) => {
                            self.progressed_of(&arguments, parameters)
                        }
                        _ => Ok(Passed::Other),
                    };
                }
                Value::Sort(..)
                | Value::Constructed(_)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Local(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(Passed::Other),
            }
        }
    }

    /// The variable a value that waits is made of by projections and
    /// applications alone, and whether the first of them is a
    /// projection. O(the eliminations).
    // tidy(decides spine_step): the variable a piece is made of, the head of its spine
    fn made_of(&self, neutral: Neutral) -> Option<(Local, bool)> {
        let local = self.state().region().piece_of(Value::Neutral(neutral))?;
        let mut at = neutral;
        while let Some(of) = self.state().region()[at].of() {
            at = of;
        }
        let projected = self.state().region()[at]
            .elimination()
            .and_then(Elimination::projection)
            .is_some();
        Some((local, projected))
    }
}

/// Whether a call of a join point is a turn that waits: it gives, at a
/// binder, a wait made of that binder (`Passed::Waited`; `join.rs`).
/// O(its arguments).
#[must_use]
pub fn waits(passed: &[Passed]) -> bool {
    passed
        .iter()
        .enumerate()
        .any(|(at, passed)| *passed == Passed::Waited(at as u32))
}

/// Whether a call of a join point is a turn of a server loop: it gives,
/// at a binder of an `Effects`, what `progressed` gives of the trace that
/// binder has at the head of the turn (`Passed::Progressed`; `join.rs`).
/// O(its arguments).
#[must_use]
pub fn progresses(passed: &[Passed]) -> bool {
    passed
        .iter()
        .enumerate()
        .any(|(at, passed)| *passed == Passed::Progressed(at as u32))
}

/// Whether a call is smaller: `caller` and `callee` are the lists of the
/// two definitions, and `passed` what each argument of the call is.
/// O(the shorter list).
#[must_use]
pub fn goes_down(caller: &[Measure], callee: &[Measure], passed: &[Passed]) -> bool {
    for pair in caller.iter().zip(callee) {
        match pair {
            (Measure::Rank(from), Measure::Rank(to)) => {
                if to < from {
                    return true;
                }
                if to > from {
                    return false;
                }
            }
            (Measure::Parameter(own), Measure::Parameter(given)) => {
                match passed.get(*given as usize) {
                    Some(Passed::Piece(of)) if of == own => return true,
                    Some(Passed::Same(of)) if of == own => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}
