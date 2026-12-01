//! How a `cast` computes (`language/theory.md`, Cast, Cast-Reflexivity,
//! Indexed types).
//!
//! `cast(A, B, e, x)` is a value of `B`. It computes on the heads of the
//! two types and on the value, and never on the proof `e`, which no rule
//! reads (Pujet and Tabareau, "Observational equality: now for good",
//! POPL 2022, figure 4; "Observational Equality Meets CIC", TOPLAS 2025,
//! section 4). A value holds a cast as a neutral whose head is the cast,
//! and these rules open it:
//!
//! - two sorts, or a type that is a proposition: the value;
//! - two tuple types of one length: the tuple of the fields, each cast
//!   from its type under the fields before it to its type under those
//!   fields cast. The value need not be written as a tuple;
//! - two applications of one `type`, on a value written with a
//!   constructor, or on any value of a record (one constructor, no index)
//!   read by eta, as a tuple is: the constructor at the parameters of the second type,
//!   each field cast the same way. Where the type has an index, only
//!   where the type the constructor then gives converts with the second
//!   type: a constructor is never left at an index it is not at, since a
//!   `match` that takes its branch would read fields at types they do
//!   not have. Otherwise the cast waits, and a field of it is the field
//!   cast along it: what the cast is where an index is a field that holds
//!   the equation of the index, as the TOPLAS paper reads an indexed type
//!   (its section 6, Fordism), so the cast of the constructor is the
//!   constructor of the fields cast, and the field read from it is that
//!   field cast. A quotient is such a type;
//! - two function types of one length, once the cast is called: each
//!   argument cast back, the function called, and its result cast
//!   forward. So a cast between function types is a function up to eta;
//! - two types that convert, with no unknown solved: the value, whatever
//!   the proof is. The TOPLAS paper states this as a rule of conversion
//!   and not of reduction (its section 5.1); here opening a neutral is
//!   part of conversion, and evaluation alone never opens one.
//!
//! Two types of two heads wait for ever: their equality is `Empty`.
//!
//! What a rule finds is kept in the cell of the neutral, so a cast
//! computes once. Time: O(the fields or the binders) for a step; the
//! comparison of the two types where no rule of the heads applies, once
//! for each time the cast is opened until it succeeds. What bounds it:
//! each rule gives casts between parts of the two types, which are
//! smaller, and the bound of the check stands over the comparisons.
//!
//! Nothing proves that every chain of these steps ends in the presence
//! of every `type` the rules admit: the published proofs cover the
//! natural numbers.

use luminus_terms::{ConstructorNumber, Declaration};
use luminus_work::for_rules::WorkForRules;

use crate::layer::Converting;
use crate::spine::{Spine, Stepped};
use crate::value::{
    Arguments, Cast, CastNode, Closure, Elimination, Head, Neutral, RigidNode, Value,
};
use luminus_work::layer::Nesting;
use luminus_work::run::Wrong;

type Answer<T> = Result<T, Wrong>;

/// What a cast between two applications of one `type` makes of a
/// constructor.
enum Constructed {
    /// The constructor at the second type.
    Whole(Value),
    /// Its fields cast, where the constructor is not at the second type's
    /// index: the cast waits, and a field of it is read here.
    AtAnotherIndex(Arguments),
}

/// Two values to compare.
type Pair = (Value, Value);

impl<'s> Converting<'s> {
    /// A value of the type `from` seen at the type `to`, where no proof
    /// is kept.
    pub(crate) fn cast_value(&mut self, from: Value, to: Value, value: Value) -> Value {
        self.state_mut()
            .values()
            .cast(CastNode::new(from, to, value, None, None))
    }

    /// A value of the type `from` cast to the type `to` and opened by
    /// the rules of a cast, for a reader that needs no proof: none where
    /// the cast waits, which holds its proof as a term and so cannot
    /// stand with none.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn cast_opened(&mut self, from: Value, to: Value, value: Value) -> Answer<Option<Value>> {
        let cast = self.cast_value(from, to, value);
        let opened = self.weak_head(cast)?;
        if let Value::Neutral(neutral) = opened
            && let Head::Cast(_) = self.state().region()[neutral].head()
        {
            return Ok(None);
        }
        Ok(Some(opened))
    }

    /// A spine over a cast, opened by a rule of a cast (`spine.rs`): the
    /// cast alone, or the cast called by the node above it; none where
    /// its head is no cast or the cast waits. O(1) where the head is no
    /// cast.
    pub(crate) fn cast_step(&mut self, spine: &Spine) -> Answer<Option<Stepped>> {
        let Head::Cast(cast) = self.state().region()[spine.lowest()].head() else {
            return Ok(None);
        };
        if let Some(value) = self.nested(|check| check.cast_alone(cast))? {
            return Ok(Some(Stepped::kept(spine, 0, value)));
        }
        let Some(&above) = spine.nodes().get(1) else {
            return Ok(None);
        };
        if let Some(Elimination::Project(field)) = self.state().region()[above].elimination() {
            return Ok(self
                .nested(|check| check.cast_projected(cast, field))?
                .map(|value| Stepped::kept(spine, 1, value)));
        }
        Ok(self
            .nested(|check| check.cast_called(cast, above))?
            .map(|value| Stepped::kept(spine, 1, value)))
    }

    /// A field of a cast that waits: of a constructor between two
    /// applications of one `type` that it is not at, the field cast along
    /// it. None otherwise.
    fn cast_projected(&mut self, cast: Cast, field: u32) -> Answer<Option<Value>> {
        let node = self.state().region()[cast];
        let (from, to) = (self.weak_head(node.from())?, self.weak_head(node.to())?);
        let (Value::Rigid(left), Value::Rigid(right)) = (from, to) else {
            return Ok(None);
        };
        let (left, right) = (self.state().region()[left], self.state().region()[right]);
        Ok(
            match self.cast_constructor(left, right, (from, to), node.value())? {
                Some(Constructed::AtAnotherIndex(fields)) => {
                    let field = fields
                        .start()
                        .checked_add(field)
                        .ok_or(Wrong::malformed())?;
                    if field >= fields.start() + fields.count() {
                        return Err(Wrong::malformed());
                    }
                    self.state().region().value(field)
                }
                Some(Constructed::Whole(_)) | None => None,
            },
        )
    }

    /// What a cast is by its two types and its value.
    fn cast_alone(&mut self, cast: Cast) -> Answer<Option<Value>> {
        let node = self.state().region()[cast];
        let (from, to) = (self.weak_head(node.from())?, self.weak_head(node.to())?);
        if from == to {
            return Ok(Some(node.value()));
        }
        let by_heads = match (from, to) {
            (Value::Sort(..), Value::Sort(..)) => Some(node.value()),
            (Value::TupleType(left), Value::TupleType(right)) => {
                self.cast_fields(left, right, node.value())?
            }
            (Value::Rigid(left), Value::Rigid(right)) => {
                let (left, right) = (self.state().region()[left], self.state().region()[right]);
                match self.cast_constructor(left, right, (from, to), node.value())? {
                    Some(Constructed::Whole(value)) => Some(value),
                    Some(Constructed::AtAnotherIndex(_)) | None => None,
                }
            }
            _ => None,
        };
        if by_heads.is_some() {
            return Ok(by_heads);
        }
        if self.is_proposition(to)? {
            return Ok(Some(node.value()));
        }
        Ok(self
            .converts_as_it_stands(from, to)?
            .then_some(node.value()))
    }

    /// A cast between two tuple types: field by field.
    fn cast_fields(&mut self, from: Closure, to: Closure, value: Value) -> Answer<Option<Value>> {
        let (mut from, mut to) = (self.telescope_of(from)?, self.telescope_of(to)?);
        if from.count() != to.count() {
            return Ok(None);
        }
        let fields = self.state_mut().values().reserve(from.count() as usize);
        for field in 0..from.count() {
            let (source, target) = (self.parameter(&from)?, self.parameter(&to)?);
            let projected = self.evaluating(|machine, work| machine.project(work, value, field))?;
            let seen = self.cast_value(source, target, projected);
            self.give(&mut from, projected)?;
            self.give(&mut to, seen)?;
            self.state_mut().values().give(fields.start() + field, seen);
        }
        Ok(Some(self.state_mut().values().tuple(fields)))
    }

    /// A cast between two applications of one `type`, on a value written
    /// with a constructor: the constructor at the second type, or its
    /// fields cast where the constructor is not at the second type's
    /// index.
    fn cast_constructor(
        &mut self,
        from: RigidNode,
        to: RigidNode,
        (from_type, to_type): Pair,
        value: Value,
    ) -> Answer<Option<Constructed>> {
        if !self.state().same_global(from.global(), to.global()) {
            return Ok(None);
        }
        let Some(Declaration::Former { parameters, .. }) =
            self.state().declaration(self.work(), from.global())
        else {
            return Ok(None);
        };
        let value = self.weak_head(value)?;
        let (written, number) = match self
            .evaluating(|machine, work| machine.constructor_of(work, value))?
        {
            Some(found) => found,
            // A record is read by eta, its constructor at its fields, as
            // a tuple is: observational type theory takes a record as
            // negative.
            // Between two types that convert the cast is its value
            // (Cast-Reflexivity), which `cast_alone` reads after this.
            None if self.converts_as_it_stands(from_type, to_type)? => return Ok(None),
            None => match self.record(from_type)? {
                Some(record) if let Some(constructor) = record.constructor => {
                    let (count, fields) = (record.parameters, record.fields());
                    let given = constructor.arguments().unwrap_or(Arguments::NONE);
                    let arguments = self.state_mut().values().reserve((count + fields) as usize);
                    for parameter in 0..count {
                        let at = self.state().region().value(given.start() + parameter);
                        self.state_mut()
                            .values()
                            .give(arguments.start() + parameter, at.ok_or(Wrong::malformed())?);
                    }
                    for field in 0..fields {
                        let projected =
                            self.evaluating(|machine, work| machine.project(work, value, field))?;
                        self.state_mut()
                            .values()
                            .give(arguments.start() + count + field, projected);
                    }
                    let arguments = (count + fields > 0).then_some(arguments);
                    (
                        RigidNode::new(constructor.mention(), arguments),
                        ConstructorNumber::ONLY,
                    )
                }
                _ => return Ok(None),
            },
        };
        let given = written.arguments().unwrap_or(Arguments::NONE);
        let seen_at = to.arguments().unwrap_or(Arguments::NONE);
        let (Some(at_from), Some(at_to)) = (
            self.state()
                .constructor_mention(self.work(), from.mention(), number),
            self.state()
                .constructor_mention(self.work(), to.mention(), number),
        ) else {
            return Err(Wrong::malformed());
        };
        let (source, _) = self.fields_of(from, at_from)?;
        let (target, _) = self.fields_of(to, at_to)?;
        let arguments = self.state_mut().values().reserve(given.count() as usize);
        for parameter in 0..parameters {
            let of_type = self.state().region().value(seen_at.start() + parameter);
            self.state_mut().values().give(
                arguments.start() + parameter,
                of_type.ok_or(Wrong::malformed())?,
            );
        }
        let result = match (source, target) {
            (Some(mut source), Some(mut target)) => {
                for field in parameters..given.count() {
                    let (before, after) = (self.parameter(&source)?, self.parameter(&target)?);
                    let held = self.state().region().value(given.start() + field);
                    let held = held.ok_or(Wrong::malformed())?;
                    let seen = self.cast_value(before, after, held);
                    self.give(&mut source, held)?;
                    self.give(&mut target, seen)?;
                    self.state_mut()
                        .values()
                        .give(arguments.start() + field, seen);
                }
                Some(self.result(&target)?)
            }
            _ => None,
        };
        // An index is what the constructor says it is: the constructor
        // stands at the second type only where the type it gives there
        // is that type.
        if seen_at.count() > parameters {
            let gives = match result {
                Some(result) => result,
                None => {
                    self.evaluating(|machine, work| machine.declared_type(work, written.mention()))?
                }
            };
            if !self.converts_as_it_stands(gives, to_type)? {
                return Ok(
                    result.map(|_| Constructed::AtAnotherIndex(arguments.skipping(parameters)))
                );
            }
        }
        // A constructor that takes nothing holds no arguments.
        Ok(Some(Constructed::Whole(self.evaluating(
            |machine, work| {
                machine.made_rigid(work, written.at((given.count() > 0).then_some(arguments)))
            },
        ))))
    }

    /// A cast between two function types, called: `called` is the
    /// neutral that calls it.
    fn cast_called(&mut self, cast: Cast, called: Neutral) -> Answer<Option<Value>> {
        let Some(Elimination::Apply(given)) = self.state().region()[called].elimination() else {
            return Ok(None);
        };
        let node = self.state().region()[cast];
        let (Value::FunctionType(from), Value::FunctionType(to)) =
            (self.weak_head(node.from())?, self.weak_head(node.to())?)
        else {
            return Ok(None);
        };
        let (mut from, mut to) = (self.telescope_of(from)?, self.telescope_of(to)?);
        // A cast between two function types whose kinds are not both
        // found waits.
        if from.count() != to.count()
            || to.count() != given.count()
            || from.kind().is_none()
            || from.kind() != to.kind()
        {
            return Ok(None);
        }
        let back = self.state_mut().values().reserve(given.count() as usize);
        for position in 0..given.count() {
            let (source, target) = (self.parameter(&from)?, self.parameter(&to)?);
            let argument = self.state().region().value(given.start() + position);
            let argument = argument.ok_or(Wrong::malformed())?;
            let seen = self.cast_value(target, source, argument);
            self.give(&mut to, argument)?;
            self.give(&mut from, seen)?;
            self.state_mut()
                .values()
                .give(back.start() + position, seen);
        }
        let (source, target) = (self.result(&from)?, self.result(&to)?);
        let result = self.evaluating(|machine, work| machine.applied(work, node.value(), back))?;
        Ok(Some(self.cast_value(source, target, result)))
    }

    /// The parts of two casts that a comparison of the two compares.
    pub(crate) fn cast_parts(&self, left: Cast, right: Cast) -> [Pair; 3] {
        let (left, right) = (self.state().region()[left], self.state().region()[right]);
        // Two lists seen as arrays are one where their lists are.
        if left.seen().is_some() || right.seen().is_some() {
            return [
                (left.value(), right.value()),
                (left.value(), right.value()),
                (left.value(), right.value()),
            ];
        }
        [
            (left.from(), right.from()),
            (left.to(), right.to()),
            (left.value(), right.value()),
        ]
    }
}
