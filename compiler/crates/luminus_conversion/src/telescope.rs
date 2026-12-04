//! The telescope: the binders of a function type or the fields of a tuple
//! type read one at a time, each at its type under the values given to
//! those before it, and the record of a value read by its type or by its
//! constructor (`record_by_constructor`).
//!
//! A walk over every binder not given yet is `Aside::over_binders`
//! (`layer.rs`), on whatever layer runs it: each binder is met at its
//! type and given a new variable, a value of the walk's own, or nothing
//! where the walk stops with an answer; `open_binders` gives each a new
//! variable. Rules that loop over `parameter` and `give` themselves are
//! those a driver steps a binder at a time (a call, the binders of a
//! function type), those that walk two telescopes in step (two function
//! types compared), those that give a binder a value read from a frame
//! by its position, and some whose body is longer than the walk's.
//!
//! Time: O(1) for each binder beside what evaluating its type costs; a
//! record by its constructor, O(1) beside `record` and, where the value
//! tells nothing, `alone`. Space: the values given.

use crate::layer::Converting;
use crate::value::Arguments;
use crate::value::AsItStands;
use crate::value::Closure;
use crate::value::Environment;
use crate::value::Frame;
use crate::value::Global;
use crate::value::Local;
use crate::value::RigidNode;
use crate::value::Value;
use crate::weak_head::SettledHead;
use luminus_terms::Binder;
use luminus_terms::ConstructorNumber;
use luminus_terms::Declaration;
use luminus_terms::Kind;
use luminus_terms::Kinded;
use luminus_work::for_rules::WorkForRules;
use luminus_work::layer::Nesting;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// The telescope of a function type, with no binder given.
    ///
    /// # Errors
    ///
    /// `NotAFunction` where the type is no function type, and where it
    /// waits on an unknown, that unknown.
    pub fn telescope(&mut self, type_: Value) -> Rule<Telescope> {
        self.telescope_or(type_, Wrong::NotAFunction)
    }

    pub(crate) fn telescope_or(&mut self, type_: Value, wrong: Wrong) -> Rule<Telescope> {
        match self.settled_head(type_)?.head() {
            SettledHead::FunctionType(closure) => Ok(self.telescope_of(closure)?),
            SettledHead::Over(over) => Ok(self.over_telescope(over)?),
            other @ (SettledHead::Sort(..)
            | SettledHead::Function(_)
            | SettledHead::Rigid(_)
            | SettledHead::Constructed(_)
            | SettledHead::TupleType(_)
            | SettledHead::Tuple(_)
            | SettledHead::Local(_)
            | SettledHead::Neutral(_)
            | SettledHead::Literal(_)) => match self.row_of_type(other.into())? {
                // A proof of an equality of two functions is called.
                Some(crate::equality::Row::Pointwise(telescope)) => Ok(telescope),
                Some(crate::equality::Row::Type(type_)) => {
                    self.nested(|check| check.telescope_or(type_, wrong))
                }
                _ => Err(wrong.into()),
            },
        }
    }

    /// The fields of a type, where it is a record: a tuple type, or a
    /// `type` of one constructor applied to its parameters; the wait where
    /// its head is not known yet.
    ///
    /// # Errors
    ///
    /// The wait, and the bound of the check.
    pub(crate) fn record(&mut self, type_: Value) -> Rule<Option<Record>> {
        let settled = self.settled_head(type_)?;
        Ok(self.record_read(settled)?)
    }

    /// The fields of a head read, where it is a record: of a `Settled`
    /// head, or of a value read as it stands by a reader that says so.
    pub(crate) fn record_read(
        &mut self,
        head: impl Into<AsItStands>,
    ) -> Result<Option<Record>, Wrong> {
        let former = match head.into().value() {
            Value::TupleType(closure) => {
                return Ok(Some(Record {
                    telescope: Some(self.telescope_of(closure)?),
                    parameters: 0,
                    constructor: None,
                }));
            }
            Value::Rigid(rigid) => self.state().region()[rigid],
            Value::Sort(..)
            | Value::Constructed(_)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return Ok(None),
        };
        // Eta reads a value as its constructor at its fields: only where
        // values are one by their constructors. A class of a quotient is
        // no record, and only a `match` reads its value.
        if self.values_of(former.global()).by_constructors().is_none() {
            return Ok(None);
        }
        // A proof of an equality is read by the fields of what the
        // equality stands for.
        if let Some(equality) = self.equality_of(former) {
            return match self.row(equality)? {
                Some(crate::equality::Row::Fields(telescope, parameters)) => Ok(Some(Record {
                    telescope: Some(telescope),
                    parameters,
                    constructor: None,
                })),
                // The type the row stands for, read as it stands as the
                // equality was.
                Some(crate::equality::Row::Type(type_)) => self.nested(|check| {
                    let read = check.weak_head(type_)?.as_it_stands();
                    check.record_read(read)
                }),
                _ => Ok(None),
            };
        }
        let Some((_, parameters, _)) = self
            .state()
            .declaration(self.work(), former.global())
            .and_then(Declaration::former)
        else {
            return Ok(None);
        };
        // A `type` with an index has no eta: which constructor a value
        // is of says what its indices are.
        if former.given().count() != parameters {
            return Ok(None);
        }
        let [mention] = self
            .state()
            .constructor_mentions(self.work(), former.mention())[..]
        else {
            return Ok(None);
        };
        let constructor = RigidNode::new(mention, former.arguments());
        let (telescope, _) = self.fields_of(former, mention)?;
        Ok(Some(Record {
            telescope,
            parameters,
            constructor: Some(constructor),
        }))
    }

    /// The fields of a value of a type, read off its constructor
    /// (`language/memory.md`, Records), with the number of the
    /// constructor: those of the record (`record`), else of the
    /// constructor `value` is at its weak head, as a branch that refined
    /// it knows, else of the one constructor its type leaves by its
    /// indices and can be built (`alone`). None where nothing tells the
    /// constructor. A field is read through it, by a projection or in a
    /// cell, and the type of a field that waits is read through it too
    /// (`type_of_waiting`); only a record has eta. O(1) beside `record`,
    /// and `alone` where the value tells nothing.
    ///
    /// # Errors
    ///
    /// The unknown the type or an index waits on, and the bound.
    pub(crate) fn record_by_constructor(
        &mut self,
        type_: Value,
        value: Option<Value>,
    ) -> Rule<Option<(Record, ConstructorNumber)>> {
        self.record_told(type_, Told::Value(value))
    }

    /// The fields of a value of a type by the constructor told: of the
    /// record, of the one a value is at or else the one its type leaves
    /// alone, or of the one named.
    pub(crate) fn record_told(
        &mut self,
        type_: Value,
        told: Told,
    ) -> Rule<Option<(Record, ConstructorNumber)>> {
        if let Some(record) = self.record(type_)? {
            return Ok(match told {
                Told::Constructor(number) if number != ConstructorNumber::ONLY => None,
                Told::Value(_) | Told::Constructor(_) => Some((record, ConstructorNumber::ONLY)),
            });
        }
        let Some(former) = self
            .settled_head(type_)?
            .member_applied(self.state().region())
        else {
            return Ok(None);
        };
        // A class of a quotient has no field: only a `match` reads it.
        if self.values_of(former.global()).by_constructors().is_none() {
            return Ok(None);
        }
        let Some((_, parameters, _)) = self
            .state()
            .declaration(self.work(), former.global())
            .and_then(Declaration::former)
        else {
            return Ok(None);
        };
        let named = matches!(told, Told::Constructor(_));
        let told = match told {
            Told::Value(Some(value)) => {
                let weak = self.weak_head(value)?;
                self.evaluating(|machine, work| machine.constructor_of(work, weak))?
                    .map(|node| node.number())
            }
            Told::Value(None) => None,
            Told::Constructor(number) => Some(number),
        };
        let number = match told {
            Some(number) => number,
            None => match self.alone(type_)? {
                Some(number) => number,
                None => return Ok(None),
            },
        };
        let mentions = self
            .state()
            .constructor_mentions(self.work(), former.mention());
        let Some(&mention) = number.item(&mentions) else {
            // A number named past the constructors is no field.
            return match named {
                true => Ok(None),
                false => Err(Wrong::malformed().into()),
            };
        };
        let (telescope, _) = self.fields_of(former, mention)?;
        // The constructor at the parameters of the type, its indices left.
        let arguments = former
            .arguments()
            .map(|given| given.first(parameters).ok_or(Wrong::malformed()))
            .transpose()?;
        Ok(Some((
            Record {
                telescope,
                parameters,
                constructor: Some(RigidNode::new(mention, arguments)),
            },
            number,
        )))
    }

    pub(crate) fn telescope_of(&mut self, closure: Closure) -> Result<Telescope, Wrong> {
        let node = self.state().region()[closure];
        let (kind, count, _) = self.state().shape(self.work(), node)?;
        Ok(Telescope {
            closure,
            outside: node.environment(),
            kind: match kind {
                Kinded::Is(kind) => Some(kind),
                Kinded::Waits(_) => None,
            },
            frame: self.state_mut().values().frame(node.environment(), count),
            given: 0,
            count: count as u32,
            row: None,
        })
    }

    /// A telescope that shows a row of an `Equal` over its binders.
    pub(crate) fn telescope_with_row(
        &mut self,
        mut telescope: Telescope,
        row: crate::value::RowNode,
    ) -> Telescope {
        if row.pointwise().is_some() {
            // A proof of an equality of two functions is erased.
            telescope.kind = Some(Kind::Erased);
        }
        telescope.row = Some(self.state_mut().values().row(row));
        telescope
    }

    /// The binders a row type is over (`equality.rs`, `row_part_binders`). A
    /// proof of it is erased.
    pub(crate) fn over_telescope(&mut self, over: crate::value::Over) -> Result<Telescope, Wrong> {
        let node = self.state().region()[over];
        let mut telescope = self.row_part_binders(node)?.ok_or(Wrong::malformed())?;
        telescope.kind = Some(Kind::Erased);
        telescope.row = Some(over);
        Ok(telescope)
    }

    fn row_of(&self, telescope: &Telescope) -> Option<crate::value::RowNode> {
        Some(self.state().region()[telescope.row?])
    }

    pub(crate) fn next_binder(&self, telescope: &Telescope) -> Result<Binder, Wrong> {
        let node = self.state().region()[telescope.closure];
        self.state()
            .binder(self.work(), node, telescope.given as usize)
            .map_err(|_| Wrong::ArgumentCount)
    }

    /// The values given to the binders of a telescope so far.
    pub(crate) fn given(&self, telescope: &Telescope) -> Arguments {
        self.state()
            .region()
            .frame_values(telescope.frame, telescope.given)
    }

    pub fn inside(telescope: &Telescope) -> Environment {
        Environment::of(telescope.outside, telescope.frame, telescope.given)
    }

    /// The type of the next binder, under the values given so far.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn parameter(&mut self, telescope: &Telescope) -> Result<Value, Wrong> {
        self.parameter_at(telescope, telescope.given)
    }

    /// The type of the binder at `position`, one given or the next, under
    /// the values given to those before it.
    fn parameter_at(&mut self, telescope: &Telescope, position: u32) -> Result<Value, Wrong> {
        if let Some((types, parameters)) = self
            .row_of(telescope)
            .and_then(crate::value::RowNode::fields)
        {
            let field = position
                .checked_sub(parameters)
                .filter(|field| *field < types.count())
                .ok_or(Wrong::ArgumentCount)?;
            return self
                .state()
                .region()
                .argument(types, field)
                .ok_or(Wrong::malformed());
        }
        let node = self.state().region()[telescope.closure];
        let binder = self
            .state()
            .binder(self.work(), node, position as usize)
            .map_err(|_| Wrong::ArgumentCount)?;
        let instance = node.instance();
        let inside = Environment::of(telescope.outside, telescope.frame, position);
        Ok(self
            .evaluating(|machine, work| machine.evaluate(work, instance, binder.type_, inside))?)
    }

    /// Each binder given so far that takes a value in hand
    /// (`Binder::in_hand`), with the value given it and its type under
    /// the values before it: what a call asks of its arguments. O(the
    /// binders given) beside the types of those that take one.
    ///
    /// # Errors
    ///
    /// What evaluating a type refuses.
    pub fn given_in_hand(&mut self, telescope: &Telescope) -> Result<Vec<(Value, Value)>, Wrong> {
        let node = self.state().region()[telescope.closure];
        let given = self.given(telescope);
        let mut taken = Vec::new();
        for position in 0..telescope.given {
            let binder = self
                .state()
                .binder(self.work(), node, position as usize)
                .map_err(|_| Wrong::ArgumentCount)?;
            if !binder.in_hand {
                continue;
            }
            let type_ = self.parameter_at(telescope, position)?;
            let value = self
                .state()
                .region()
                .argument(given, position)
                .ok_or(Wrong::malformed())?;
            taken.push((value, type_));
        }
        Ok(taken)
    }

    /// Gives the next binder its value, which a rule found of its type: a
    /// proposer gives a value it made by `give_fitted`
    /// (`writer/applied.rs`).
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub(crate) fn give(
        &mut self,
        telescope: &mut Telescope,
        value: impl Into<Value>,
    ) -> Result<(), Wrong> {
        let value = value.into();
        if telescope.given == telescope.count {
            return Err(Wrong::ArgumentCount);
        }
        self.state_mut()
            .values()
            .give_in_frame(telescope.frame, telescope.given, value);
        telescope.given += 1;
        Ok(())
    }

    /// Gives the next binder a new variable of its type.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn bind(&mut self, telescope: &mut Telescope) -> Result<Local, Wrong> {
        let type_ = self.parameter(telescope)?;
        let local = self.state_mut().values().local(type_);
        self.give(telescope, local)?;
        Ok(local)
    }

    /// The result type, or the body of a function, once every binder has a
    /// value.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where a binder has none.
    pub fn result(&mut self, telescope: &Telescope) -> Result<Value, Wrong> {
        if telescope.given != telescope.count {
            return Err(Wrong::ArgumentCount);
        }
        if let Some(row) = self.row_of(telescope)
            && row.over().is_some()
        {
            let given = self.given(telescope);
            return self.part_past_its_binders(row, Some(given));
        }
        let node = self.state().region()[telescope.closure];
        let (_, _, Some(result)) = self.state().shape(self.work(), node)? else {
            return Err(Wrong::malformed());
        };
        let result = self.evaluating(|machine, work| {
            machine.evaluate(work, node.instance(), result, Self::inside(telescope))
        })?;
        match self.row_of(telescope) {
            Some(crate::value::RowNode::Pointwise {
                former,
                left,
                right,
            }) => {
                let given = self.given(telescope);
                let left = self.evaluating(|machine, work| machine.applied(work, left, given))?;
                let right = self.evaluating(|machine, work| machine.applied(work, right, given))?;
                Ok(self.equal_at(former, result, left, right)?)
            }
            _ => Ok(result),
        }
    }

    /// The value of a type that has one value, built: a tuple type or a
    /// `type` of one constructor, each field of which is built so. None
    /// for any other type: a proposition and a token have one value and
    /// no term that builds it, and so has a function type into such a
    /// type, which has no body to build here. Whether a type has one value
    /// is `OneValue` (`convert.rs`). O(the fields, at every depth).
    ///
    /// # Errors
    ///
    /// The unknown the type or the type of a field waits on.
    pub fn one_value(&mut self, type_: Value) -> Rule<Option<Value>> {
        self.one_value_inside(type_, &mut Vec::new())
    }

    fn one_value_inside(&mut self, type_: Value, inside: &mut Vec<Global>) -> Rule<Option<Value>> {
        let type_ = self.weak_head(type_)?;
        if let Some(unknown) = self.state().flexible(type_) {
            return Err(Refusal::Stuck(unknown));
        }
        let Some(mut record) = self.record(type_)? else {
            return Ok(None);
        };
        // A record met again inside its own fields has no value built
        // this way.
        if let Some(constructor) = record.constructor {
            if inside
                .iter()
                .any(|other| self.state().same_global(*other, constructor.global()))
            {
                return Ok(None);
            }
            inside.push(constructor.global());
        }
        // A tuple holds its fields alone: what its telescope was given
        // before them (the frames of the row of an `Equal`) is no field.
        let before = record
            .telescope
            .as_ref()
            .map_or(0, |telescope| telescope.given);
        let mut whole = true;
        for _ in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::malformed().into());
            };
            let field = self.parameter(telescope)?;
            let Some(value) = self.nested(|check| check.one_value_inside(field, inside))? else {
                whole = false;
                break;
            };
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::malformed().into());
            };
            self.give(telescope, value)?;
        }
        if record.constructor.is_some() {
            inside.pop();
        }
        if !whole {
            return Ok(None);
        }
        let given = record.telescope.map(|telescope| self.given(&telescope));
        Ok(Some(match record.constructor {
            Some(constructor) => self.evaluating(|machine, work| {
                machine.member_at(
                    work,
                    constructor.at(given.filter(|given| given.count() > 0)),
                )
            })?,
            None => self.state_mut().values().tuple(match given {
                Some(given) => given.skipping(before).ok_or(Wrong::malformed())?,
                None => Arguments::NONE,
            }),
        }))
    }
}

/// The binders of a function type, or of a function, some given.
#[derive(Debug)]
pub struct Telescope {
    pub closure: Closure,
    pub outside: Environment,
    /// The kind, where it is found; none where it waits, or is the
    /// least so far, and is then asked where a rule reads it
    /// (`Check::telescope_kind`).
    pub kind: Option<Kind>,
    pub frame: Frame,
    pub given: u32,
    pub count: u32,
    /// Where the telescope shows the row of an `Equal`: what the row
    /// adds to the binders (`equality.rs`).
    pub row: Option<crate::value::Over>,
}

impl Telescope {
    /// How many binders there are.
    #[must_use]
    pub fn count(&self) -> u32 {
        self.count
    }

    /// How many binders have a value.
    #[must_use]
    pub fn given(&self) -> u32 {
        self.given
    }

    /// The kind of the function or of the function type, where it is
    /// found.
    #[must_use]
    pub fn kind(&self) -> Option<Kind> {
        self.kind
    }

    pub fn closure(&self) -> Closure {
        self.closure
    }
}

/// The fields of a record type: a tuple type, or a `type` of one
/// constructor at its parameters.
#[derive(Debug)]
pub struct Record {
    /// The binders of the constructor or of the tuple type, the
    /// parameters given; none for a constructor with no binder.
    pub telescope: Option<Telescope>,
    pub parameters: u32,
    /// The constructor, read where the former it was found from is
    /// (`State::constructor_mentions`), at its parameters; none for a
    /// tuple type.
    pub constructor: Option<RigidNode>,
}

impl Record {
    /// The place of a field among the binders of the constructor, by its
    /// number among the fields: past the parameters in front of them.
    #[must_use]
    pub fn binder_of_field(&self, field: u32) -> u32 {
        self.parameters + field
    }

    pub fn fields(&self) -> u32 {
        self.telescope
            .as_ref()
            .map_or(0, |telescope| telescope.count - self.parameters)
    }
}

/// What tells the constructor a record is read at
/// (`Check::record_told`).
#[derive(Clone, Copy)]
pub enum Told {
    /// A value, whose constructor at its weak head tells it, or else the
    /// one its type leaves alone; none, the one its type leaves.
    Value(Option<Value>),
    /// The constructor of that number.
    Constructor(ConstructorNumber),
}
