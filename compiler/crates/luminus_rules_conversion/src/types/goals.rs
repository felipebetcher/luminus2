//! The reading of a goal's head, a step at a time (`Check::goal_head`):
//! each function type on the way given to whoever opens it, each head
//! shown to whoever stops there before it is opened a step as conversion
//! opens it; and a value forced or read through, one level deep.
//!
//! Time: O(1) for each step beside what the step computes. Space: none.

use crate::layer::Converting;
use crate::layer::HoldsConverting;
use crate::types::telescope::Telescope;
use crate::value::Arguments;
use crate::value::Environment;
use crate::value::Local;
use crate::value::Value;
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Class;
use luminus_terms::Default;
use luminus_terms::Unknown;
use luminus_values::value::ValueForm;

impl<'s> Converting<'_, 's> {
    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn force(&mut self, value: Value) -> Result<Value, Wrong> {
        Ok(self.machine.force(self.writer, value)?)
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
    pub(crate) fn goal_reading(&self, goal: Value) -> GoalReading {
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
    // tidy(decides opened_value): the one reader of a goal's head, a step at a time
    pub(crate) fn goal_read(&mut self, reading: &mut GoalReading) -> Result<GoalRead, Wrong> {
        loop {
            let Some(forced) = reading.met.take() else {
                let forced = self.force(reading.value)?;
                if let Some(unknown) = self.machine.flexible(forced) {
                    return Ok(GoalRead::Waits(unknown));
                }
                reading.met = Some(forced);
                return Ok(GoalRead::Meets(forced));
            };
            match forced.as_it_stands_or_fault()? {
                ValueForm::FunctionType(_) => return Ok(GoalRead::FunctionType(forced)),
                // One step, as a rule that compares takes it: a
                // definition, a rule of computation, a cast, a local a
                // refinement defined.
                ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::Neutral(_)
                | ValueForm::Local(_) => match self.opened_value(forced)? {
                    Some(next) => reading.value = next,
                    None => return Ok(GoalRead::Result(reading.result)),
                },
                ValueForm::Sort(..)
                | ValueForm::Function(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => return Ok(GoalRead::Result(reading.result)),
            }
        }
    }

    /// The head of a goal read to its end by the rules' own readers
    /// (`goal_head`).
    pub(crate) fn goal_head<T, E: From<Wrong>>(
        &mut self,
        goal: Value,
        open: &mut Opens<'_, Self, E>,
        stop: &mut Stops<'_, Self, T, E>,
    ) -> Result<GoalHead<T>, E> {
        goal_head(self, |converting| converting.converting(), goal, open, stop)
    }

    /// A value as a reader that steps what is written reads it: forced, a
    /// binding opened to what it is bound to, a field known of a name that
    /// has no value opened to that part (`known.rs`), and a list of cells seen as
    /// an array (`Primitive::Sized`) as that list. Each reader that steps a
    /// value written in a type, a list among them, reads through this, so
    /// none reads a binding or a cast of its own as an atom. O(the
    /// bindings and the arrays on the way).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    // tidy(as_it_stands): a variable with a value is read through it; any other value is what it is
    pub fn read_through(
        &mut self,
        value: Value,
    ) -> Result<Value, luminus_rules_block_in_work::run::Wrong> {
        let mut value = self.force(value)?;
        loop {
            if let Some(cells) = self.machine.sized_cells(value) {
                value = self.force(cells)?;
            } else if let Some(local) = value.as_it_stands().local()
                && let Some(bound) = self.machine.opened_local(local)
            {
                value = self.force(bound)?;
            } else if let Some(neutral) = value.as_it_stands().neutral()
                && let Some(known) = self.known_field(neutral)?
            {
                value = self.force(known)?;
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

    /// The variables the refinements in force define, the innermost
    /// first: the value `local_value` gives each holds on this path
    /// alone. O(the refinements in force).
    #[must_use]
    pub fn refined_variables(&self) -> Vec<Local> {
        self.machine.region().refined_under(None)
    }

    /// What each binder of a telescope, given or not, writes beside its
    /// type, in order: what whoever reads the entries of a call arranges
    /// them by. O(the binders).
    ///
    /// # Errors
    ///
    /// `Malformed` for a telescope of no function type.
    pub fn signature(&self, telescope: &Telescope) -> Result<Vec<Sign>, Wrong> {
        let closure = self.machine.region()[telescope.closure()];
        (0..telescope.count() as usize)
            .map(|position| {
                let binder = self.machine.binder(self.writer, closure, position)?;
                Ok(Sign {
                    name: binder
                        .name
                        .map(|name| self.machine.text(self.writer, closure, name).to_owned()),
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
}

/// The reading of a goal's head in work (`Check::goal_reading`): the
/// value to read next, the result so far, and the value met that its
/// reader has not said it stops at.
#[derive(Clone, Copy, Debug)]
pub(crate) struct GoalReading {
    value: Value,
    result: Value,
    met: Option<Value>,
}

impl GoalReading {
    /// Goes on from the result of the function type met, which its
    /// reader opened.
    pub(crate) fn goes_on(&mut self, opened: Value) {
        self.value = opened;
        self.result = opened;
    }

    /// The result of the last function type opened, or the goal itself
    /// where none was.
    #[must_use]
    pub(crate) fn result(&self) -> Value {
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

/// The head of a goal, read a step at a time (`Converting::goal_reading`)
/// by whoever holds the parts conversion reads, which `converting` lends
/// as the view at each step: each value met on the way is shown to
/// `stop`, which says what it is where the reading stops there, and a
/// function type it does not stop at is given to `open`, which gives its
/// result or leaves it as the result. The one reader of a goal's head:
/// the rules read a goal with it, and the checker with its holder, so
/// `stop` and `open` are given what they read with. O(the steps to the
/// head and the binders opened).
///
/// # Errors
///
/// What `open` and `stop` refuse, and the bound of the check.
// tidy(handed_code): the one reader of a goal's head, for the rules and the checker alike: `stop`
// and `open` are given the holder alone, and no view of the rules is held across them, since each
// step is lent the view again (`converting`)
pub fn goal_head<'s, H, T, E: From<Wrong>>(
    holder: &mut H,
    converting: for<'c> fn(&'c mut H) -> Converting<'c, 's>,
    goal: Value,
    open: &mut Opens<'_, H, E>,
    stop: &mut Stops<'_, H, T, E>,
) -> Result<GoalHead<T>, E> {
    let mut reading = converting(holder).goal_reading(goal);
    loop {
        match converting(holder).goal_read(&mut reading)? {
            GoalRead::Waits(unknown) => return Ok(GoalHead::Waits(unknown)),
            GoalRead::Result(result) => return Ok(GoalHead::Result(result)),
            GoalRead::Meets(forced) => {
                if let Some(said) = stop(holder, forced)? {
                    return Ok(GoalHead::Stopped(said, forced));
                }
            }
            GoalRead::FunctionType(function) => match open(holder, function)? {
                Some(opened) => reading.goes_on(opened),
                None => return Ok(GoalHead::Result(reading.result())),
            },
        }
    }
}

/// A step of the reading of a goal's head (`Check::goal_read`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum GoalRead {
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
