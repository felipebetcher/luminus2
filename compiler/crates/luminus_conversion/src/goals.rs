//! The reading of a goal's head, a step at a time (`Check::goal_head`):
//! each function type on the way given to whoever opens it, each head
//! shown to whoever stops there before it is opened a step as conversion
//! opens it; and a value forced or read through, one level deep.
//!
//! Time: O(1) for each step beside what the step computes. Space: none.

use crate::layer::Converting;
use crate::telescope::Telescope;
use crate::value::Arguments;
use crate::value::ClosureNode;
use crate::value::Environment;
use crate::value::Flexible;
use crate::value::Local;
use crate::value::Value;
use luminus_terms::Class;
use luminus_terms::Default;
use luminus_terms::Unknown;
use luminus_work::run::Wrong;

impl<'s> Converting<'_, 's> {
    pub(crate) fn flexible_shape(&self, flexible: Flexible) -> (Unknown, Environment) {
        let node = self.machine.region()[flexible];
        (node.unknown(), node.environment())
    }

    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn force(&mut self, value: Value) -> Result<Value, Wrong> {
        Ok(self.evaluating(|machine, work| machine.force(work, value))?)
    }

    /// The reading of the head of a goal, a step at a time
    /// (`goal_read`): each value met on the way is shown first to whoever
    /// reads, which says what it is where the reading stops there; a
    /// function type it does not stop at is opened by the reader, which
    /// gives its result or leaves it as the result; a member at its
    /// arguments or a value that waits is opened one step as a rule that
    /// compares opens it (`opened_value`). So a definition that plays a
    /// role is met before it unfolds to what it stands for: the one
    /// reader of a goal's head, for the rule of a judgment, the driver of
    /// the deciders, the table of instances and what decided arithmetic
    /// reads of a proposition. This is how Lean reads the head constant
    /// of a goal under reducible unfolding. O(1).
    #[must_use]
    pub fn goal_reading(&self, goal: Value) -> GoalReading {
        GoalReading {
            value: goal,
            result: goal,
            met: None,
        }
    }

    /// The next step of the reading of a goal's head. O(the steps to the
    /// next value met).
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn goal_read(&mut self, reading: &mut GoalReading) -> Result<GoalRead, Wrong> {
        loop {
            let Some(forced) = reading.met.take() else {
                let forced = self.force(reading.value)?;
                if let Some(unknown) = self.machine.flexible(forced) {
                    return Ok(GoalRead::Waits(unknown));
                }
                reading.met = Some(forced);
                return Ok(GoalRead::Meets(forced));
            };
            match forced {
                Value::FunctionType(_) => return Ok(GoalRead::FunctionType(forced)),
                // One step, as a rule that compares takes it: a
                // definition, a rule of computation, a cast, a local a
                // refinement defined.
                Value::Rigid(_) | Value::Constructed(_) | Value::Neutral(_) | Value::Local(_) => {
                    match self.opened_value(forced)? {
                        Some(next) => reading.value = next,
                        None => return Ok(GoalRead::Result(reading.result)),
                    }
                }
                Value::Sort(..)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(GoalRead::Result(reading.result)),
            }
        }
    }

    /// The head of a goal read to its end by the rules' own readers,
    /// with `stop` and `open` as `goal_reading` says.
    pub(crate) fn goal_head<T, E: From<Wrong>>(
        &mut self,
        goal: Value,
        open: &mut Opens<'_, Self, E>,
        stop: &mut Stops<'_, Self, T, E>,
    ) -> Result<GoalHead<T>, E> {
        let mut reading = self.goal_reading(goal);
        loop {
            match self.goal_read(&mut reading)? {
                GoalRead::Waits(unknown) => return Ok(GoalHead::Waits(unknown)),
                GoalRead::Result(result) => return Ok(GoalHead::Result(result)),
                GoalRead::Meets(forced) => {
                    if let Some(said) = stop(self, forced)? {
                        return Ok(GoalHead::Stopped(said, forced));
                    }
                }
                GoalRead::FunctionType(function) => match open(self, function)? {
                    Some(opened) => reading.goes_on(opened),
                    None => return Ok(GoalHead::Result(reading.result())),
                },
            }
        }
    }

    /// A value as a reader that steps what is written reads it: forced, a
    /// binding opened to what it is bound to, and a list of cells seen as
    /// an array (`Primitive::Sized`) as that list. Each reader that steps a
    /// value written in a type, a list among them, reads through this, so
    /// none reads a binding or a cast of its own as an atom. O(the
    /// bindings and the arrays on the way).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_through(&mut self, value: Value) -> Result<Value, luminus_work::run::Wrong> {
        let mut value = self.force(value)?;
        loop {
            if let Some(cells) = self.machine.sized_cells(value) {
                value = self.force(cells)?;
            } else if let Some(local) = value.as_it_stands().local()
                && let Some(bound) = self.machine.opened_local(local)
            {
                value = self.force(bound)?;
            } else {
                return Ok(value);
            }
        }
    }

    /// One value of a run of arguments.
    ///
    /// # Errors
    ///
    /// `Malformed` where the run has no such value.
    pub fn argument_at(&self, arguments: Arguments, position: u32) -> Result<Value, Wrong> {
        if position >= arguments.count() {
            return Err(Wrong::malformed());
        }
        self.machine
            .region()
            .argument(arguments, position)
            .ok_or(Wrong::malformed())
    }

    /// The binders at which two environments of one scope of `depth`
    /// binders hold different values, innermost first: the level of the
    /// binder, its value in `home` and its value in `read`. None where
    /// one of them does not hold that many values. The walk stops at the
    /// first frame the two share, so it costs the binders from the
    /// innermost to the last that differs, and nothing in the scope
    /// outside them.
    #[must_use]
    pub fn differing(
        &self,
        mut home: Environment,
        mut read: Environment,
        depth: luminus_terms::Depth,
    ) -> Option<Vec<Differs>> {
        let mut differ = Vec::new();
        let mut binders = depth.binders();
        while home != read {
            let level = binders.next_back()?;
            let (at_home, in_read) = (self.innermost(&mut home)?, self.innermost(&mut read)?);
            if at_home != in_read {
                differ.push(Differs {
                    level,
                    home: at_home,
                    read: in_read,
                });
            }
        }
        Some(differ)
    }

    /// The innermost value of an environment, which is left as the
    /// environment outside that value.
    fn innermost(&self, environment: &mut Environment) -> Option<Value> {
        let frame = environment.frame()?;
        let node = self.machine.region()[frame];
        let value = self
            .machine
            .region()
            .frame_value(frame, environment.visible() - 1)?;
        *environment = Environment::of(node.parent(), frame, environment.visible() - 1);
        Some(value)
    }

    /// The variable a value is a path of, and the fields read of it, the
    /// first read first (`luminus_values`, `Region::path_of`); none for
    /// any other value. O(the projections).
    #[must_use]
    pub fn path_of(&self, value: Value) -> Option<(Local, Vec<u32>)> {
        self.machine.region().path_of(value)
    }

    /// What a binding is bound to; none for a variable.
    #[must_use]
    pub fn local_value(&mut self, local: Local) -> Option<Value> {
        self.machine.opened_local(local)
    }

    /// What each binder of a telescope, given or not, writes beside its
    /// type, in order: what whoever reads the entries of a call arranges
    /// them by. O(the binders).
    ///
    /// # Errors
    ///
    /// `Malformed` for a telescope of no function type.
    pub fn signature(&self, telescope: &Telescope) -> Result<Vec<Sign>, Wrong> {
        let closure = self.closure_of(telescope);
        (0..telescope.count() as usize)
            .map(|position| {
                let binder = self.machine.binder(&*self.writer, closure, position)?;
                Ok(Sign {
                    name: binder
                        .name
                        .map(|name| self.machine.text(&*self.writer, closure, name).to_owned()),
                    mark: binder.mark,
                    asked: match binder.default {
                        Default::Written => Asked::Written,
                        Default::Found => Asked::Found,
                        Default::Given(_) => Asked::Given,
                    },
                })
            })
            .collect()
    }

    pub(crate) fn closure_of(&self, telescope: &Telescope) -> ClosureNode {
        self.machine.region()[telescope.closure()]
    }
}

/// The reading of a goal's head in work (`Check::goal_reading`): the
/// value to read next, the result so far, and the value met that its
/// reader has not said it stops at.
#[derive(Clone, Copy, Debug)]
pub struct GoalReading {
    value: Value,
    result: Value,
    met: Option<Value>,
}

impl GoalReading {
    /// Goes on from the result of the function type met, which its
    /// reader opened.
    pub fn goes_on(&mut self, opened: Value) {
        self.value = opened;
        self.result = opened;
    }

    /// The result of the last function type opened, or the goal itself
    /// where none was.
    #[must_use]
    pub fn result(&self) -> Value {
        self.result
    }
}

/// What the reading of a goal's head met (`Check::goal_head`).
#[derive(Clone, Copy, Debug)]
pub enum GoalHead<T> {
    /// A head the reader stopped at, with what it said of it, and the goal
    /// there.
    Stopped(T, Value),
    /// An unknown of whoever runs the rules that the head waits on.
    Waits(Unknown),
    /// No head it stopped at: the result of the last function type
    /// opened, or the goal itself where none was.
    Result(Value),
}

/// A step of the reading of a goal's head (`Check::goal_read`).
#[derive(Clone, Copy, Debug)]
pub enum GoalRead {
    /// A value met on the way, forced: its reader stops at it, or reads
    /// on.
    Meets(Value),
    /// A function type its reader did not stop at: it opens it and goes
    /// on from its result (`GoalReading::goes_on`), or leaves it as the
    /// result.
    FunctionType(Value),
    /// The unknown of whoever runs the rules that the head waits on.
    Waits(Unknown),
    /// No head its reader stopped at: the result of the last function
    /// type opened, or the goal itself where none was.
    Result(Value),
}

/// What a binder asks of a call: an entry, or nothing where it writes a
/// default, which makes it implicit (`language/syntax.md`, Application).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Asked {
    Written,
    /// `= _`.
    Found,
    /// `= e`.
    Given,
}

/// A binder at which two environments of one scope differ.
#[derive(Clone, Copy, Debug)]
pub struct Differs {
    /// The binder.
    pub level: luminus_terms::BinderLevel,
    pub home: Value,
    pub read: Value,
}

/// What opens a function type on the way to a goal's head: its result,
/// or none to leave it as the result (`Check::goal_head`).
pub type Opens<'f, C, E> = dyn FnMut(&mut C, Value) -> Result<Option<Value>, E> + 'f;

/// What a binder writes beside its type.
#[derive(Clone, Debug)]
pub struct Sign {
    pub name: Option<String>,
    pub mark: Option<Class>,
    pub asked: Asked,
}

/// What a reader of a goal says of a head it stops at, or none to open it
/// a step (`Check::goal_head`).
pub type Stops<'f, C, T, E> = dyn FnMut(&mut C, Value) -> Result<Option<T>, E> + 'f;

/// The rules of this module, as the layers above reach them: each lends
/// the view and runs the rule of the same name on it. O(1) beside it.
impl<'s> crate::layer::ConversionLayer<'s> {
    #[inline]
    pub fn force(&mut self, value: Value) -> Result<Value, Wrong> {
        self.view().force(value)
    }

    #[inline]
    #[must_use]
    pub fn goal_reading(&mut self, goal: Value) -> GoalReading {
        self.view().goal_reading(goal)
    }

    #[inline]
    pub fn goal_read(&mut self, reading: &mut GoalReading) -> Result<GoalRead, Wrong> {
        self.view().goal_read(reading)
    }

    #[inline]
    pub fn read_through(&mut self, value: Value) -> Result<Value, luminus_work::run::Wrong> {
        self.view().read_through(value)
    }

    #[inline]
    pub fn argument_at(&mut self, arguments: Arguments, position: u32) -> Result<Value, Wrong> {
        self.view().argument_at(arguments, position)
    }

    #[inline]
    #[must_use]
    pub fn differing(
        &mut self,
        home: Environment,
        read: Environment,
        depth: luminus_terms::Depth,
    ) -> Option<Vec<Differs>> {
        self.view().differing(home, read, depth)
    }

    #[inline]
    #[must_use]
    pub fn path_of(&mut self, value: Value) -> Option<(Local, Vec<u32>)> {
        self.view().path_of(value)
    }

    #[inline]
    #[must_use]
    pub fn local_value(&mut self, local: Local) -> Option<Value> {
        self.view().local_value(local)
    }

    #[inline]
    pub fn signature(&mut self, telescope: &Telescope) -> Result<Vec<Sign>, Wrong> {
        self.view().signature(telescope)
    }
}
