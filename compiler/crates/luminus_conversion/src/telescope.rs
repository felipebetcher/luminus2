//! The telescope: the binders of a function type or the fields of a tuple
//! type read one at a time, each at its type under the values given to
//! those before it, and the record of a value read by its type.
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
//! Time: O(1) for each binder beside what evaluating its type costs.
//! Space: the values given.

use crate::layer::Converting;
use crate::value::Arguments;
use crate::value::Closure;
use crate::value::Environment;
use crate::value::Frame;
use crate::value::Global;
use crate::value::RigidNode;
use crate::value::Value;
use luminus_terms::Binder;
use luminus_terms::Declaration;
use luminus_terms::Kind;
use luminus_terms::Kinded;
use luminus_work::for_rules::WorkForRules;
use luminus_work::layer::Nesting;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// Why a value is not what a rule asks: it waits on the unknown at its
    /// head, or it is wrong.
    pub(crate) fn refuse(&self, value: Value, wrong: Wrong) -> Refusal {
        match self.state().flexible(value) {
            Some(unknown) => Refusal::Stuck(unknown),
            None => Refusal::Wrong(wrong),
        }
    }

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
        match self.weak_head(type_)? {
            Value::FunctionType(closure) => Ok(self.telescope_of(closure)?),
            Value::Over(over) => Ok(self.over_telescope(over)?),
            other => match self.row_of_type(other)? {
                // A proof of an equality of two functions is called.
                Some(crate::equality::Row::Pointwise(telescope)) => Ok(telescope),
                Some(crate::equality::Row::Type(type_)) => {
                    self.nested(|check| check.telescope_or(type_, wrong))
                }
                _ => Err(self.refuse(other, wrong)),
            },
        }
    }

    /// The fields of a type, where it is a record: a tuple type, or a
    /// `type` of one constructor applied to its parameters.
    pub(crate) fn record(&mut self, type_: Value) -> Result<Option<Record>, Wrong> {
        let former = match self.weak_head(type_)? {
            Value::TupleType(closure) => {
                return Ok(Some(Record {
                    telescope: Some(self.telescope_of(closure)?),
                    parameters: 0,
                    constructor: None,
                }));
            }
            Value::Rigid(rigid) => self.state().region()[rigid],
            _ => return Ok(None),
        };
        // A class of a quotient is no record: only a `match` reads its
        // value.
        if self.is_known(former.global(), |known| {
            matches!(known, luminus_terms::Known::Quotient { .. })
        }) {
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
                Some(crate::equality::Row::Type(type_)) => self.nested(|check| check.record(type_)),
                _ => Ok(None),
            };
        }
        let Some(Declaration::Former { parameters, .. }) =
            self.state().declaration(self.work(), former.global())
        else {
            return Ok(None);
        };
        // A `type` with an index has no eta: which constructor a value
        // is of says what its indices are.
        if former.arguments().map_or(0, |given| given.count()) != parameters {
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
        if matches!(row, crate::value::RowNode::Pointwise { .. }) {
            // A proof of an equality of two functions is erased.
            telescope.kind = Some(Kind::Erased);
        }
        telescope.row = Some(self.state_mut().values().row(row));
        telescope
    }

    /// The binders of one of the two types a row type is over, anew: those
    /// of a function type or of a tuple type, or the fields of a
    /// constructor of a `type` applied, its parameters given. The answer
    /// holds how many are given.
    fn side_telescope(
        &mut self,
        type_: Value,
        constructor: Option<u32>,
    ) -> Result<(Telescope, u32), Wrong> {
        match (self.weak_head(type_)?, constructor) {
            (Value::FunctionType(closure) | Value::TupleType(closure), None) => {
                Ok((self.telescope_of(closure)?, 0))
            }
            (Value::Rigid(rigid), Some(number)) => {
                let node = self.state().region()[rigid];
                let constructor = self
                    .state()
                    .constructor_mention(self.work(), node.mention(), number as usize)
                    .ok_or(Wrong::Malformed)?;
                let telescope = self.fields_of(node, constructor)?.0;
                let telescope = telescope.ok_or(Wrong::Malformed)?;
                let given = telescope.given;
                Ok((telescope, given))
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// The binders a row type is over: the first of its first type. A
    /// proof of it is erased.
    pub(crate) fn over_telescope(&mut self, over: crate::value::Over) -> Result<Telescope, Wrong> {
        let crate::value::RowNode::Over {
            left,
            constructor,
            upto,
            ..
        } = self.state().region()[over]
        else {
            return Err(Wrong::Malformed);
        };
        let (mut telescope, given) = self.side_telescope(left, constructor)?;
        telescope.count = given + upto;
        telescope.kind = Some(Kind::Erased);
        telescope.row = Some(over);
        Ok(telescope)
    }

    /// What a row type gives once its binders have values: the `Equal`
    /// of the type of the next binder of its first type and of that of
    /// its second, whose binders before are given the values cast, or of
    /// the two results past the last binder. O(the binders).
    fn over_result(
        &mut self,
        telescope: &Telescope,
        node: crate::value::RowNode,
    ) -> Result<Value, Wrong> {
        let crate::value::RowNode::Over {
            former,
            sort,
            left,
            right,
            constructor,
            ..
        } = node
        else {
            return Err(Wrong::Malformed);
        };
        let (mut one, given) = self.side_telescope(left, constructor)?;
        let (mut other, _) = self.side_telescope(right, constructor)?;
        let values = self.given(telescope);
        for position in given..values.count() {
            let value = self.state().region().value(values.start() + position);
            let value = value.ok_or(Wrong::Malformed)?;
            let (before, after) = (self.parameter(&one)?, self.parameter(&other)?);
            let seen = self.cast_value(before, after, value);
            self.give(&mut one, value)?;
            self.give(&mut other, seen)?;
        }
        let (of_one, of_other) = if one.given < one.count {
            (self.parameter(&one)?, self.parameter(&other)?)
        } else {
            (
                self.nested(|check| check.result(&one))?,
                self.nested(|check| check.result(&other))?,
            )
        };
        Ok(self.equal_at(former, sort, of_one, of_other))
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
        if let Some(crate::value::RowNode::Fields { types, parameters }) = self.row_of(telescope) {
            let field = telescope
                .given
                .checked_sub(parameters)
                .filter(|field| *field < types.count())
                .ok_or(Wrong::ArgumentCount)?;
            return self
                .state()
                .region()
                .value(types.start() + field)
                .ok_or(Wrong::Malformed);
        }
        let binder = self.next_binder(telescope)?;
        let instance = self.state().region()[telescope.closure].instance();
        Ok(self.evaluating(|machine, work| {
            machine.evaluate(work, instance, binder.type_, Self::inside(telescope))
        })?)
    }

    /// Gives the next binder its value, which a rule found of its type: a
    /// proposer gives a value it made by `give_fitted`
    /// (`writer/applied.rs`).
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub(crate) fn give(&mut self, telescope: &mut Telescope, value: Value) -> Result<(), Wrong> {
        if telescope.given == telescope.count {
            return Err(Wrong::ArgumentCount);
        }
        let start = self.state().region()[telescope.frame].start();
        self.state_mut()
            .values()
            .give(start + telescope.given, value);
        telescope.given += 1;
        Ok(())
    }

    /// Gives the next binder a new variable of its type.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn bind(&mut self, telescope: &mut Telescope) -> Result<Value, Wrong> {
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
        if let Some(row @ crate::value::RowNode::Over { .. }) = self.row_of(telescope) {
            return self.over_result(telescope, row);
        }
        let node = self.state().region()[telescope.closure];
        let (_, _, Some(result)) = self.state().shape(self.work(), node)? else {
            return Err(Wrong::Malformed);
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
                Ok(self.equal_at(former, result, left, right))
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
                return Err(Wrong::Malformed.into());
            };
            let field = self.parameter(telescope)?;
            let Some(value) = self.nested(|check| check.one_value_inside(field, inside))? else {
                whole = false;
                break;
            };
            let Some(telescope) = &mut record.telescope else {
                return Err(Wrong::Malformed.into());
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
            Some(constructor) => self
                .state_mut()
                .values()
                .rigid(constructor.at(given.filter(|given| given.count() > 0))),
            None => self
                .state_mut()
                .values()
                .tuple(given.map_or(Arguments::NONE, |given| given.skipping(before))),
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
    pub fn fields(&self) -> u32 {
        self.telescope
            .as_ref()
            .map_or(0, |telescope| telescope.count - self.parameters)
    }
}
