//! `Equal`, `cast` and `ap` as values (`language/theory.md`, Conversion
//! and equality): what an `Equal` stands for, how a `cast` computes, and
//! a `match` that takes its branch by the type of its scrutinee.
//!
//! **Rows.** `Equal(T, a, b)` is the former the library states to be
//! `Equal`, and stays that former as a value: a `match` on a proof of it
//! refines as on any `type` with an index, and two equalities are
//! compared as written first. Where a rule reads more, `row` gives the
//! type it stands for by the head of `T`, the first row of the table of
//! the language that applies, as CIC^obs computes an equality (Pujet and
//! Tabareau, POPL 2022, figure 4; TOPLAS 2025, section 4). A row that is
//! a function type or a tuple type no term writes is a term of a block
//! the checker writes once in the check of a block (`Shape`, `Rows`),
//! read under the
//! values that give it: each binder's type and the result are functions
//! applied by computing (`Family`). So whoever reads a row reads a type
//! as any other, and nothing else knows of rows.
//!
//! Two function types or two tuple types whose binders write different
//! marks are `Empty` where a binder holds its values apart by its marks,
//! and their row of parts where none does: the classes of the binders'
//! types say it, each a property read where the row is read
//! (`waiting.rs`). Where a class is not known, the equality stays as
//! written.
//!
//! A field of a side is equal to the field of the other at the type it
//! has under the other's fields: the field is cast there, and the cast is
//! its value where the two types are one. Where neither side of an
//! equality at a `type` of one constructor is written and the type
//! reaches itself through its fields, the row is not opened: it would
//! open for ever, as eta for such a record would.
//!
//! **Casts.** `cast(A, B, e, x)` computes on the heads of its two types
//! and on its value, never on `e`: between tuple types field by field;
//! between two applications of one `type`, on a value written with a
//! constructor or a record read by eta, the constructor at the second
//! type's parameters with its fields cast, where the type it then gives
//! is the second type; between function types, once called, the
//! argument cast back and the result cast forward; between sorts, to a
//! proposition, or between two types that convert, the value. Otherwise
//! it waits.
//!
//! Time: a row is O(the binders or the fields of the head of `T`); a
//! step of a cast O(its fields or binders), and where no rule of the
//! heads applies one comparison of its two types. Space: the values
//! those make, and one block for each shape of row read in the check.

use std::hash::{Hash, Hasher};
use std::sync::Arc;

use luminus_structures::{Filled, Handle, Interned};

use luminus_terms::{
    Binder, Block, Declaration, Default, Form, Kind, Known, Read, Stating, Term, TermBuilder,
};

use crate::evaluate::Reader;
use crate::features::properties::class::TypeClass;
use crate::values::{
    Cast, Closure, Elimination, Environment, Family, Global, Head, Instance, Node, Spine, Value,
    Values,
};
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::Wrong;

/// An `Equal` taken apart: its former, the type of its two sides, and
/// the two sides.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Equality {
    pub(crate) former: (Global, Instance),
    pub(crate) of: Value,
    pub(crate) left: Value,
    pub(crate) right: Value,
}

/// A row no term of a program writes: the shape of a term of the
/// checker's own block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Shape {
    /// `(t0, ..., tn)`: a tuple type of fields of the types given.
    Fields(u32),
    /// `function (x0: b0, x1: b1(x0), ...) -> r(x0, ...)`, of a kind.
    Over(Kind, u32),
    /// `(to: function (p: A) -> B, back: function (q: B) -> A)`.
    BothWays,
}

/// A run of the parts of two types of one shape: the two closures, each
/// with the values given before its first binder, and the parts, by the
/// index of the binder each is after.
type Run = ((Closure, Values), (Closure, Values), Vec<u32>);

/// The head of a type, for two types of two heads: none for a type that
/// waits, a sort and a proposition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TypeHead {
    Function(Kind, usize),
    Tuple(usize),
    Former(Global),
}

impl<'w, 'b> Reader<'w, 'b> {
    /// A value at its weak head as an `Equal` at all its arguments.
    pub(crate) fn as_equality(self, value: Value) -> Option<Equality> {
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = self.store().node(value)
        else {
            return None;
        };
        if !matches!(self.known(global), Some(Known::Equal { .. })) {
            return None;
        }
        let [of, left, right] = *self.store().list(arguments) else {
            return None;
        };
        Some(Equality {
            former: (global, instance),
            of,
            left,
            right,
        })
    }

    /// `Equal(of, left, right)` of a former.
    pub(crate) fn equal_at(
        self,
        (former, instance): (Global, Instance),
        of: Value,
        left: Value,
        right: Value,
    ) -> Value {
        let store = self.store();
        store.value(Node::Rigid {
            global: former,
            instance,
            arguments: store.values(&[of, left, right]),
        })
    }

    /// The type a value of `type_` is read as: its weak head, an `Equal`
    /// read as its row as far as rows open.
    pub(crate) fn read_type(self, work: &mut Work<'_>, type_: Value) -> Result<Value, Wrong> {
        let mut type_ = self.weak_head(type_).driven(work)?;
        while let Some(equality) = self.as_equality(type_) {
            match work.nested(|work| self.row(work, equality))? {
                Some(row) => type_ = self.weak_head(row).driven(work)?,
                None => break,
            }
        }
        Ok(type_)
    }

    /// What an `Equal` stands for, by the head of the type of its sides;
    /// none where it stays as written.
    pub(crate) fn row(
        self,
        work: &mut Work<'_>,
        equality: Equality,
    ) -> Result<Option<Value>, Wrong> {
        work.step()?;
        let store = self.store();
        let Some(Known::Equal { unit, empty }) = self.known(equality.former.0) else {
            return Err(Wrong::Malformed);
        };
        let known = |target| {
            let (global, instance) =
                self.global(equality.former.0.source, equality.former.1, target, None);
            self.mention(global, instance)
        };
        let of = self.weak_head(equality.of).driven(work)?;
        match store.node(of) {
            Node::FunctionType { kind, closure } => {
                return self.pointwise(work, equality, kind, closure).map(Some);
            }
            Node::Sort { class, .. } => {
                if class == Some(luminus_terms::Class::Proposition)
                    || (self.is_proposition(work, equality.left)?
                        && self.is_proposition(work, equality.right)?)
                {
                    return self
                        .shaped(work, Shape::BothWays, &[equality.left, equality.right])
                        .map(Some);
                }
                let (left, right) = (
                    self.type_head(work, equality.left)?,
                    self.type_head(work, equality.right)?,
                );
                return match (left, right) {
                    (Some(left), Some(right)) if left != right => known(empty).map(Some),
                    (Some(TypeHead::Former(former)), Some(_))
                        if !matches!(
                            self.declaration(former),
                            Some(Declaration::Former { .. })
                        ) =>
                    {
                        Ok(None)
                    }
                    (Some(_), Some(_)) => {
                        let Some(alike) = self.of_one_shape(work, equality)? else {
                            return Ok(None);
                        };
                        // Two function types or tuple types whose binders
                        // hold their values apart by their marks are
                        // apart, which the classes of the binders' types
                        // say; where one is not known, the equality stays.
                        match self.marks_apart(work, equality.left, equality.right)? {
                            Some(true) => known(empty).map(Some),
                            Some(false) => Ok(Some(alike)),
                            None => Ok(None),
                        }
                    }
                    _ => Ok(None),
                };
            }
            _ => {}
        }
        if self.is_proposition(work, of)? {
            return known(unit).map(Some);
        }
        match store.node(of) {
            Node::TupleType(closure) => {
                let count = self.binders(closure) as u32;
                self.fields_row(
                    work,
                    equality,
                    (closure, &[], &[]),
                    count,
                    [equality.left, equality.right],
                )
                .map(Some)
            }
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let arguments = store.list(arguments).to_vec();
                if self.known(global) == Some(Known::Natural) {
                    let (left, right) = (
                        self.weak_head(equality.left).driven(work)?,
                        self.weak_head(equality.right).driven(work)?,
                    );
                    if let (Node::Natural { .. }, Node::Natural { .. }) =
                        (store.node(left), store.node(right))
                    {
                        return known(if left == right { unit } else { empty }).map(Some);
                    }
                    // Two numbers that compute to closed ones, read past
                    // the successors each step gives.
                    if let (Some(left), Some(right)) = (
                        self.closed_number(work, left)?,
                        self.closed_number(work, right)?,
                    ) {
                        return known(if left == right { unit } else { empty }).map(Some);
                    }
                }
                self.row_at_type(
                    work,
                    equality,
                    (global, instance),
                    &arguments,
                    known(empty)?,
                )
            }
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } if matches!(self.known(global), Some(Known::FixedInteger { .. })) => {
                let word = |work: &mut Work<'_>, side| -> Result<_, Wrong> {
                    Ok(match store.node(self.weak_head(side).driven(work)?) {
                        Node::Word {
                            negative,
                            magnitude,
                            ..
                        } => Some((negative, magnitude)),
                        _ => None,
                    })
                };
                match (word(work, equality.left)?, word(work, equality.right)?) {
                    (Some(left), Some(right)) => {
                        known(if left == right { unit } else { empty }).map(Some)
                    }
                    _ => self.of_numbers(work, equality, of),
                }
            }
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } if matches!(self.declaration(global), Some(Declaration::External { .. })) => {
                // Two float literals are one where their bits are
                // (`language/memory.md`, Floats).
                if matches!(
                    self.known(global),
                    Some(Known::Former {
                        table: Some(luminus_terms::Table::Float),
                        ..
                    })
                ) {
                    let left = self.weak_head(equality.left).driven(work)?;
                    let right = self.weak_head(equality.right).driven(work)?;
                    return match (self.float_literal(left), self.float_literal(right)) {
                        (Some(left), Some(right)) => {
                            let left = self.weak_head(left).driven(work)?;
                            let right = self.weak_head(right).driven(work)?;
                            known(if left == right { unit } else { empty }).map(Some)
                        }
                        _ => Ok(None),
                    };
                }
                self.of_view(work, equality, of)
            }
            _ => Ok(None),
        }
    }

    /// Whether two function types or two tuple types hold the values of
    /// a binder apart by its two marks (`language/theory.md`, The class),
    /// each read at the class of its own type under the binders of its
    /// side before it. Two that write the same marks are not. None where
    /// no binder is apart and a class is not known: not known whatever
    /// the type variables stand for, not given yet, or read past the
    /// context (`class_at_depth`).
    fn marks_apart(
        self,
        work: &mut Work<'_>,
        left: Value,
        right: Value,
    ) -> Result<Option<bool>, Wrong> {
        let store = self.store();
        let (left, right) = (
            self.weak_head(left).driven(work)?,
            self.weak_head(right).driven(work)?,
        );
        let (one, other) = match (store.node(left), store.node(right)) {
            (
                Node::FunctionType { closure: one, .. },
                Node::FunctionType { closure: other, .. },
            )
            | (Node::TupleType(one), Node::TupleType(other)) => (one, other),
            _ => return Ok(Some(false)),
        };
        let count = self.binders(one).min(self.binders(other));
        let marks = |index| (self.binder_mark(one, index), self.binder_mark(other, index));
        let Some(last) = (0..count).rev().find(|index| {
            let (one, other) = marks(*index);
            one != other
        }) else {
            return Ok(Some(false));
        };
        let (mut one_reader, mut other_reader) = (self, self);
        let mut variables = Vec::with_capacity(last + 1);
        let mut answer = Some(false);
        for index in 0..=last {
            let one_type = self.binder_type_slice(one, &variables).driven(work)?;
            let other_type = self.binder_type_slice(other, &variables).driven(work)?;
            let (one_mark, other_mark) = marks(index);
            if one_mark != other_mark {
                let classes = (
                    one_reader.class_at_depth(work, one_type)?,
                    other_reader.class_at_depth(work, other_type)?,
                );
                let apart = match classes {
                    (Some(one_class), Some(other_class)) => {
                        TypeClass::apart((one_mark, one_class), (other_mark, other_class))
                    }
                    _ => None,
                };
                match apart {
                    Some(true) => return Ok(Some(true)),
                    Some(false) => {}
                    None => answer = None,
                }
            }
            let (inside, variable) = one_reader.bound(one_type);
            one_reader = inside;
            other_reader = other_reader.bound(other_type).0;
            variables.push(variable);
        }
        Ok(answer)
    }

    /// The row of two integers of a fixed type: the equality of their
    /// numbers, `natural` of each where the type is unsigned and `integer`
    /// of each where it is signed or its sign is not known. The member
    /// that reads the number is the one the block states it reads of the
    /// former; none where it states none.
    fn of_numbers(
        self,
        work: &mut Work<'_>,
        equality: Equality,
        of: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Some((former, _, arguments)) = self.applied(of) else {
            return Ok(None);
        };
        let signed = !matches!(
            self.number_type(work, of)?,
            crate::number_values::NumberType::Fixed { signed: false, .. }
        );
        let stating = if signed {
            Stating::IntegerOf
        } else {
            Stating::NaturalOf
        };
        let Some((reads, instance)) = self
            .world
            .rules
            .as_ref()
            .ok()
            .and_then(|rules| rules.stated(stating, Some(former)))
        else {
            return Ok(None);
        };
        let Some(Known::NumberOf { of: system, .. }) = self.known(reads) else {
            return Err(Wrong::NoRule);
        };
        let (system, at) = self.global(reads.source, instance, system, None);
        let system = self.mention(system, at)?;
        let function = self.mention(reads, instance)?;
        // `natural(width, x)` and `integer(sign, width, x)`: the arguments
        // of the type, the sign aside where it is unsigned.
        let keys = &arguments[usize::from(!signed).min(arguments.len())..];
        let number = |work: &mut Work<'_>, side| {
            let mut given = keys.to_vec();
            given.push(side);
            self.apply_slice(function, &given).driven(work)
        };
        let left = number(work, equality.left)?;
        let right = number(work, equality.right)?;
        Ok(Some(self.equal_at(equality.former, system, left, right)))
    }

    /// The row of two values of a declared former with a view into a
    /// number system: the equality of their numbers. The view is the
    /// instance of `View` the block states it reads of the former, at the
    /// arguments of the former; none where it states none, or where the
    /// system is no `Natural` or `Integer`.
    fn of_view(
        self,
        work: &mut Work<'_>,
        equality: Equality,
        of: Value,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some((former, _, arguments)) = self.applied(of) else {
            return Ok(None);
        };
        let Some((view, instance)) = self
            .world
            .rules
            .as_ref()
            .ok()
            .and_then(|rules| rules.stated(Stating::View, Some(former)))
        else {
            return Ok(None);
        };
        if !matches!(self.known(view), Some(Known::ViewOf { .. })) {
            return Err(Wrong::NoRule);
        }
        let declared = self.declared_type(work, view, instance)?;
        let mut view = self.mention(view, instance)?;
        let mut type_ = declared;
        if !arguments.is_empty() {
            let Node::FunctionType { closure, .. } =
                store.node(self.weak_head(declared).driven(work)?)
            else {
                return Ok(None);
            };
            type_ = self.result_slice(closure, &arguments).driven(work)?;
            view = self.apply_slice(view, &arguments).driven(work)?;
        }
        let type_ = self.weak_head(type_).driven(work)?;
        let Some((_, _, given)) = self.rigid_parts(type_) else {
            return Ok(None);
        };
        let Some(&system) = given.get(1) else {
            return Ok(None);
        };
        let system_head = self.weak_head(system).driven(work)?;
        if !self.rigid_parts(system_head).is_some_and(|(global, _, _)| {
            matches!(
                self.known(global),
                Some(Known::Natural | Known::Integer { .. })
            )
        }) {
            return Ok(None);
        }
        let number = self.project(view, 0).driven(work)?;
        let left = self.apply_slice(number, &[equality.left]).driven(work)?;
        let right = self.apply_slice(number, &[equality.right]).driven(work)?;
        Ok(Some(self.equal_at(equality.former, system, left, right)))
    }

    /// The row at a function type: under its binders, the equality of
    /// the two sides called on them.
    fn pointwise(
        self,
        work: &mut Work<'_>,
        equality: Equality,
        kind: Kind,
        closure: Closure,
    ) -> Result<Value, Wrong> {
        let store = self.store();
        let count = self.binders(closure) as u32;
        let mut parts = Vec::with_capacity(count as usize + 1);
        for index in 0..count {
            parts.push(self.binder_family(work, closure, Values::NONE, index)?);
        }
        parts.push(store.family(Family::Pointwise {
            equal: equality.former,
            closure,
            left: equality.left,
            right: equality.right,
        }));
        self.shaped(work, Shape::Over(kind, count), &parts)
    }

    /// The type of the binder `index` of `closure` after `given`, as the
    /// row of a shape reads it: the type itself for the first binder past
    /// those given, and a function of the binders before it for any
    /// other.
    fn binder_family(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        given: Values,
        index: u32,
    ) -> Result<Value, Wrong> {
        let store = self.store();
        if index as usize == store.list(given).len() {
            return self
                .binder_type_slice(closure, store.list(given))
                .driven(work);
        }
        Ok(store.family(Family::Binder {
            closure,
            given,
            index,
        }))
    }

    /// A function no term writes, applied.
    pub(crate) fn family_applied(
        self,
        work: &mut Work<'_>,
        family: Family,
        arguments: &[Value],
    ) -> Result<Value, Wrong> {
        let store = self.store();
        match family {
            Family::Binder {
                closure,
                given,
                index,
            } => {
                let mut before = store.list(given).to_vec();
                before.extend_from_slice(arguments);
                if before.len() != index as usize {
                    return Err(Wrong::Malformed);
                }
                self.binder_type_slice(closure, &before).driven(work)
            }
            Family::Pointwise {
                equal,
                closure,
                left,
                right,
            } => {
                let result = self.result_slice(closure, arguments).driven(work)?;
                let left = self.apply_slice(left, arguments).driven(work)?;
                let right = self.apply_slice(right, arguments).driven(work)?;
                Ok(self.equal_at(equal, result, left, right))
            }
            Family::Part {
                equal,
                sort,
                left,
                right,
                index,
            } => {
                let (one, other) = self.parts_at(work, left, right, arguments, index)?;
                Ok(self.equal_at(equal, sort, one, other))
            }
        }
    }

    /// The part `index` of two types of one shape, the left one at
    /// `arguments` as its binders before it and the right one at them
    /// cast, each binder from its own type to the other's.
    fn parts_at(
        self,
        work: &mut Work<'_>,
        (left, left_given): (Closure, Values),
        (right, right_given): (Closure, Values),
        arguments: &[Value],
        index: u32,
    ) -> Result<(Value, Value), Wrong> {
        let store = self.store();
        let mut ones = store.list(left_given).to_vec();
        let mut others = store.list(right_given).to_vec();
        for &argument in arguments {
            let from = self.binder_type_slice(left, &ones).driven(work)?;
            let to = self.binder_type_slice(right, &others).driven(work)?;
            ones.push(argument);
            others.push(self.cast(from, to, argument));
        }
        if ones.len() != index as usize {
            return Err(Wrong::Malformed);
        }
        if index as usize == self.binders(left) {
            return Ok((
                self.result_slice(left, &ones).driven(work)?,
                self.result_slice(right, &others).driven(work)?,
            ));
        }
        Ok((
            self.binder_type_slice(left, &ones).driven(work)?,
            self.binder_type_slice(right, &others).driven(work)?,
        ))
    }

    /// The head of a type, for two types of two heads.
    fn type_head(self, work: &mut Work<'_>, type_: Value) -> Result<Option<TypeHead>, Wrong> {
        let type_ = self.weak_head(type_).driven(work)?;
        if self.is_proposition(work, type_)? {
            return Ok(None);
        }
        Ok(match self.store().node(type_) {
            Node::FunctionType { kind, closure } => {
                Some(TypeHead::Function(kind, self.binders(closure)))
            }
            Node::TupleType(closure) => Some(TypeHead::Tuple(self.binders(closure))),
            Node::Rigid { global, .. } => Some(TypeHead::Former(global)),
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } if matches!(self.declaration(global), Some(Declaration::External { .. })) => {
                Some(TypeHead::Former(global))
            }
            _ => None,
        })
    }

    /// The row of the equality of two types of one head: for each binder
    /// of two function types and for their results, for each field of two
    /// tuple types, for each field of each constructor of one `type` at
    /// two runs of arguments, the equality of the two parts under the
    /// parts before it. None for two applications of a declared former.
    fn of_one_shape(self, work: &mut Work<'_>, equality: Equality) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let left = self.weak_head(equality.left).driven(work)?;
        let right = self.weak_head(equality.right).driven(work)?;
        let mut runs: Vec<Run> = Vec::new();
        match (store.node(left), store.node(right)) {
            (
                Node::FunctionType { closure: one, .. },
                Node::FunctionType { closure: other, .. },
            ) => {
                let count = self.binders(one) as u32;
                runs.push((
                    (one, Values::NONE),
                    (other, Values::NONE),
                    (0..=count).collect(),
                ));
            }
            (Node::TupleType(one), Node::TupleType(other)) => {
                let count = self.binders(one) as u32;
                runs.push((
                    (one, Values::NONE),
                    (other, Values::NONE),
                    (0..count).collect(),
                ));
            }
            (
                Node::Rigid {
                    global,
                    instance: one_instance,
                    arguments: one_arguments,
                },
                Node::Rigid {
                    instance: other_instance,
                    arguments: other_arguments,
                    ..
                },
            ) => {
                let Some(Declaration::Former { parameters, .. }) = self.declaration(global) else {
                    return Ok(None);
                };
                let block = self.world.source(global.source);
                let given = |arguments: Values| {
                    let arguments = store.list(arguments);
                    store.values(&arguments[..(parameters as usize).min(arguments.len())])
                };
                for &member in block.constructors(global.member) {
                    let constructor = Global {
                        source: global.source,
                        member,
                    };
                    let mut closure = |instance| -> Result<Option<Closure>, Wrong> {
                        let declared = self.declared_type(&mut *work, constructor, instance)?;
                        Ok(match store.node(declared) {
                            Node::FunctionType { closure, .. } => Some(closure),
                            _ => None,
                        })
                    };
                    let one = closure(one_instance)?;
                    let other = closure(other_instance)?;
                    let (Some(one), Some(other)) = (one, other) else {
                        continue;
                    };
                    let count = self.binders(one) as u32;
                    runs.push((
                        (one, given(one_arguments)),
                        (other, given(other_arguments)),
                        (parameters..count).collect(),
                    ));
                }
            }
            _ => return Ok(None),
        }
        let mut parts = Vec::new();
        for ((left, left_given), (right, right_given), indices) in runs {
            let first = store.list(left_given).len() as u32;
            for index in indices {
                if index == first {
                    let (one, other) =
                        self.parts_at(work, (left, left_given), (right, right_given), &[], index)?;
                    parts.push(self.equal_at(equality.former, equality.of, one, other));
                    continue;
                }
                let mut over = Vec::with_capacity((index - first) as usize + 1);
                for binder in first..index {
                    over.push(self.binder_family(work, left, left_given, binder)?);
                }
                over.push(store.family(Family::Part {
                    equal: equality.former,
                    sort: equality.of,
                    left: (left, left_given),
                    right: (right, right_given),
                    index,
                }));
                parts.push(self.shaped(work, Shape::Over(Kind::Erased, index - first), &over)?);
            }
        }
        self.shaped(work, Shape::Fields(parts.len() as u32), &parts)
            .map(Some)
    }

    /// The row of an equality at a `type`, by how its two sides are
    /// written.
    fn row_at_type(
        self,
        work: &mut Work<'_>,
        equality: Equality,
        (former, instance): (Global, Instance),
        arguments: &[Value],
        empty: Value,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some(Declaration::Former { parameters, .. }) = self.declaration(former) else {
            return Ok(None);
        };
        let parameters = parameters as usize;
        let block = self.world.source(former.source);
        let written = |work: &mut Work<'_>, side| -> Result<Option<(u32, Vec<Value>)>, Wrong> {
            let side = self.weak_head(side).driven(work)?;
            let Some((constructor, _, arguments)) = self.rigid_parts(side) else {
                return Ok(None);
            };
            Ok(
                match self
                    .world
                    .source(constructor.source)
                    .declaration(constructor.member)
                {
                    Some(Declaration::Constructor {
                        former: of, number, ..
                    }) if constructor.source == former.source && of == former.member => {
                        Some((number, arguments))
                    }
                    _ => None,
                },
            )
        };
        let (left, right) = (
            written(work, equality.left)?,
            written(work, equality.right)?,
        );
        // Two classes of a quotient are equal where their values are
        // equivalent; a class is no record, so nothing else is read of
        // one.
        if let Some(Known::Quotient { equivalent }) = self.known(former) {
            let (Some((_, left)), Some((_, right))) = (&left, &right) else {
                return Ok(None);
            };
            let (Some(one), Some(other)) = (left.get(parameters), right.get(parameters)) else {
                return Err(Wrong::Malformed);
            };
            let (equivalent, at) = self.global(former.source, instance, equivalent, None);
            let mut given = arguments[..parameters.min(arguments.len())].to_vec();
            given.extend([*one, *other]);
            return Ok(Some(self.constructed(equivalent, at, &given)));
        }
        let constructors = block.constructors(former.member);
        let number = match (&left, &right) {
            (Some((one, _)), Some((other, _))) if one != other => return Ok(Some(empty)),
            (Some((one, _)), Some(_)) => *one,
            _ if constructors.len() == 1 => {
                if left.is_none() && right.is_none() && self.reaches_itself(work, former)? {
                    return Ok(None);
                }
                0
            }
            _ => return Ok(None),
        };
        let constructor = Global {
            source: former.source,
            member: constructors[number as usize],
        };
        let declared = self.declared_type(work, constructor, instance)?;
        let closure = match store.node(declared) {
            Node::FunctionType { closure, .. } if self.binders(closure) > parameters => closure,
            // A constructor with no field: the two sides are one.
            _ => {
                let Some(Known::Equal { unit, .. }) = self.known(equality.former.0) else {
                    return Err(Wrong::Malformed);
                };
                let (unit, at) =
                    self.global(equality.former.0.source, equality.former.1, unit, None);
                return self.mention(unit, at).map(Some);
            }
        };
        let count = (self.binders(closure) - parameters) as u32;
        let given = &arguments[..parameters.min(arguments.len())];
        let values = |written: Option<(u32, Vec<Value>)>, value| match written {
            Some((_, arguments)) => store.value(Node::Tuple(
                store.values(arguments.get(parameters..).unwrap_or(&[])),
            )),
            None => value,
        };
        let sides = [values(left, equality.left), values(right, equality.right)];
        self.fields_row(work, equality, (closure, given, given), count, sides)
            .map(Some)
    }

    /// The row of the fields of a tuple type or of a constructor: for
    /// each field, the `Equal`, at the type the field has under the
    /// fields of the right side, of the field of the left side cast there
    /// and of the field of the right side. A side written is the tuple of
    /// its fields; any other is read by its projections, by eta.
    fn fields_row(
        self,
        work: &mut Work<'_>,
        equality: Equality,
        (closure, left_given, right_given): (Closure, &[Value], &[Value]),
        count: u32,
        [left, right]: [Value; 2],
    ) -> Result<Value, Wrong> {
        let mut ones = left_given.to_vec();
        let mut others = right_given.to_vec();
        let mut parts = Vec::with_capacity(count as usize);
        for field in 0..count {
            let one = self.project(left, field).driven(work)?;
            let other = self.project(right, field).driven(work)?;
            let before = self.binder_type_slice(closure, &ones).driven(work)?;
            let after = self.binder_type_slice(closure, &others).driven(work)?;
            let seen = if before == after {
                one
            } else {
                self.cast(before, after, one)
            };
            parts.push(self.equal_at(equality.former, after, seen, other));
            ones.push(one);
            others.push(other);
        }
        self.shaped(work, Shape::Fields(count), &parts)
    }

    /// Whether a `type` reaches itself through the types of the fields of
    /// its constructors. O(the formers its fields mention, each once).
    fn reaches_itself(self, work: &mut Work<'_>, former: Global) -> Result<bool, Wrong> {
        let mut seen: Vec<Global> = vec![former];
        let mut pending = vec![former];
        while let Some(at) = pending.pop() {
            work.step()?;
            let block = self.world.source(at.source);
            for &constructor in block.constructors(at.member) {
                let Some(declaration) = block.declaration(constructor) else {
                    continue;
                };
                let fields = match block.form(declaration.type_()) {
                    Form::FunctionType { binders, .. } => (0..binders.len())
                        .map(|index| binders.get(index).type_)
                        .collect::<Vec<_>>(),
                    _ => Vec::new(),
                };
                for global in mentioned_formers(self, at.source, &fields) {
                    if global == former {
                        return Ok(true);
                    }
                    if !seen.contains(&global) {
                        seen.push(global);
                        pending.push(global);
                    }
                }
            }
        }
        Ok(false)
    }

    /// A row of a shape, read under `values`.
    fn shaped(self, work: &mut Work<'_>, shape: Shape, values: &[Value]) -> Result<Value, Wrong> {
        let row = self.world.rows.of(shape);
        let source = self.store().source(&row.block);
        let function = self
            .evaluate(source, Instance::OWN, Environment::EMPTY, row.term)
            .driven(work)?;
        self.apply_slice(function, values).driven(work)
    }

    /// A value of `from` seen at `to`, as its rules open it where the
    /// head of the value is read.
    pub(crate) fn cast(self, from: Value, to: Value, value: Value) -> Value {
        self.store().value(Node::Waits {
            head: Head::Cast(Cast { from, to, value }),
            spine: Spine::NONE,
        })
    }

    /// A cast given the eliminations of `spine`, opened by the rules of a
    /// cast: none where it waits.
    pub(crate) fn cast_opened(
        self,
        work: &mut Work<'_>,
        cast: Cast,
        spine: Spine,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let eliminations = store.eliminations(spine);
        let from = self.weak_head(cast.from).driven(work)?;
        let to = self.weak_head(cast.to).driven(work)?;
        let mut used = 0;
        let mut opened = None;
        if from == to {
            opened = Some(cast.value);
        } else {
            match (store.node(from), store.node(to)) {
                (Node::Sort { .. }, Node::Sort { .. }) => opened = Some(cast.value),
                (Node::TupleType(one), Node::TupleType(other)) => {
                    opened = self.cast_fields(work, one, other, cast.value)?;
                }
                (
                    Node::FunctionType {
                        kind: one_kind,
                        closure: one,
                    },
                    Node::FunctionType {
                        kind: other_kind,
                        closure: other,
                    },
                ) if one_kind == other_kind => {
                    if let Some(Elimination::Apply(arguments)) = eliminations.first() {
                        let arguments = store.list(*arguments).to_vec();
                        opened = self.cast_called(work, (one, other), cast.value, &arguments)?;
                        used = usize::from(opened.is_some());
                    }
                }
                (Node::Rigid { .. }, Node::Rigid { .. }) => {
                    opened = self.cast_constructor(work, (from, to), cast.value)?;
                }
                _ => {}
            }
        }
        if opened.is_none() && (self.is_proposition(work, to)? || self.converts(work, from, to)?) {
            opened = Some(cast.value);
        }
        match opened {
            Some(value) => self
                .eliminate_slice(value, &eliminations[used..])
                .driven(work)
                .map(Some),
            None => Ok(None),
        }
    }

    /// A cast between two tuple types: field by field, each from its type
    /// under the fields before it to its type under those fields cast.
    fn cast_fields(
        self,
        work: &mut Work<'_>,
        from: Closure,
        to: Closure,
        value: Value,
    ) -> Result<Option<Value>, Wrong> {
        let count = self.binders(from);
        if count != self.binders(to) {
            return Ok(None);
        }
        let mut ones = Vec::with_capacity(count);
        let mut others = Vec::with_capacity(count);
        for field in 0..count {
            let source = self.binder_type_slice(from, &ones).driven(work)?;
            let target = self.binder_type_slice(to, &others).driven(work)?;
            let projected = self.project(value, field as u32).driven(work)?;
            ones.push(projected);
            others.push(self.cast(source, target, projected));
        }
        let store = self.store();
        Ok(Some(store.value(Node::Tuple(store.values(&others)))))
    }

    /// A cast between two function types, called: each argument cast
    /// back, the function called, and its result cast forward.
    fn cast_called(
        self,
        work: &mut Work<'_>,
        (from, to): (Closure, Closure),
        value: Value,
        arguments: &[Value],
    ) -> Result<Option<Value>, Wrong> {
        let count = self.binders(from);
        if count != self.binders(to) || count != arguments.len() {
            return Ok(None);
        }
        let mut back = Vec::with_capacity(count);
        for (position, &argument) in arguments.iter().enumerate() {
            let source = self.binder_type_slice(from, &back).driven(work)?;
            let target = self
                .binder_type_slice(to, &arguments[..position])
                .driven(work)?;
            back.push(self.cast(target, source, argument));
        }
        let source = self.result_slice(from, &back).driven(work)?;
        let target = self.result_slice(to, arguments).driven(work)?;
        let called = self.apply_slice(value, &back).driven(work)?;
        Ok(Some(self.cast(source, target, called)))
    }

    /// A cast between two applications of one `type`, on a value written
    /// with a constructor or a record read by eta: the constructor at the
    /// parameters of the second type, each field cast, where the type the
    /// constructor then gives converts with the second type.
    fn cast_constructor(
        self,
        work: &mut Work<'_>,
        (from, to): (Value, Value),
        value: Value,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let (
            Node::Rigid {
                global: former,
                instance,
                arguments: from_arguments,
            },
            Node::Rigid {
                global: other,
                instance: to_instance,
                arguments: to_arguments,
            },
        ) = (store.node(from), store.node(to))
        else {
            return Ok(None);
        };
        if former != other {
            return Ok(None);
        }
        let Some(Declaration::Former { parameters, .. }) = self.declaration(former) else {
            return Ok(None);
        };
        let parameters = parameters as usize;
        let block = self.world.source(former.source);
        let from_arguments = store.list(from_arguments).to_vec();
        let to_arguments = store.list(to_arguments).to_vec();
        let value = self.weak_head(value).driven(work)?;
        let written = self.rigid_parts(value).filter(|(constructor, _, _)| {
            matches!(
                self.world.source(constructor.source).declaration(constructor.member),
                Some(Declaration::Constructor { former: of, .. })
                    if constructor.source == former.source && of == former.member
            )
        });
        let (constructor, fields) = match written {
            Some((constructor, _, arguments)) => (
                constructor,
                arguments.get(parameters..).unwrap_or(&[]).to_vec(),
            ),
            // A record is read by eta, as a tuple is: one constructor, no
            // index, no quotient. Between two types that convert the cast
            // is its value, which the caller reads.
            None => {
                let [member] = *block.constructors(former.member) else {
                    return Ok(None);
                };
                let constructor = Global {
                    source: former.source,
                    member,
                };
                if from_arguments.len() != parameters
                    || matches!(self.known(former), Some(Known::Quotient { .. }))
                    || self.converts(work, from, to)?
                {
                    return Ok(None);
                }
                let count = self
                    .declared_binders(constructor)
                    .unwrap_or(0)
                    .saturating_sub(parameters);
                let mut fields = Vec::with_capacity(count);
                for field in 0..count {
                    fields.push(self.project(value, field as u32).driven(work)?);
                }
                (constructor, fields)
            }
        };
        let to_parameters = to_arguments
            .get(..parameters)
            .ok_or(Wrong::Malformed)?
            .to_vec();
        let from_parameters = from_arguments
            .get(..parameters)
            .ok_or(Wrong::Malformed)?
            .to_vec();
        let declared = self.declared_type(work, constructor, instance)?;
        let to_declared = self.declared_type(work, constructor, to_instance)?;
        let mut ones = from_parameters;
        let mut others = to_parameters;
        let gives = match (store.node(declared), store.node(to_declared)) {
            (
                Node::FunctionType { closure: one, .. },
                Node::FunctionType { closure: other, .. },
            ) => {
                if self.binders(one) != parameters + fields.len() {
                    return Err(Wrong::Malformed);
                }
                for field in fields {
                    let source = self.binder_type_slice(one, &ones).driven(work)?;
                    let target = self.binder_type_slice(other, &others).driven(work)?;
                    ones.push(field);
                    others.push(self.cast(source, target, field));
                }
                self.result_slice(other, &others).driven(work)?
            }
            _ => to_declared,
        };
        // An index is what the constructor says it is: the constructor
        // stands at the second type only where the type it gives there
        // is that type.
        if to_arguments.len() > parameters && !self.converts(work, gives, to)? {
            return Ok(None);
        }
        Ok(Some(self.constructed(constructor, to_instance, &others)))
    }

    /// The arguments a `match` on `scrutinee` takes the branch of the one
    /// constructor of its type at (`language/theory.md`, Indexed types):
    /// where the type is a `type` of one constructor that has no field or
    /// is a proposition, once the indices convert, whatever the value
    /// is. Its fields are then proofs of what they state.
    pub(crate) fn taken_by_its_type(
        self,
        work: &mut Work<'_>,
        scrutinee: Value,
    ) -> Result<Option<Vec<Value>>, Wrong> {
        let store = self.store();
        if !matches!(
            store.node(scrutinee),
            Node::Waits { .. } | Node::Proof { .. }
        ) {
            return Ok(None);
        }
        let Some(type_) = self.type_of(work, scrutinee)? else {
            return Ok(None);
        };
        let type_ = self.weak_head(type_).driven(work)?;
        let Node::Rigid {
            global: former,
            instance,
            arguments,
        } = store.node(type_)
        else {
            return Ok(None);
        };
        let Some(Declaration::Former { parameters, .. }) = self.declaration(former) else {
            return Ok(None);
        };
        let parameters = parameters as usize;
        let block = self.world.source(former.source);
        let [member] = *block.constructors(former.member) else {
            return Ok(None);
        };
        if matches!(self.known(former), Some(Known::Quotient { .. })) {
            return Ok(None);
        }
        let constructor = Global {
            source: former.source,
            member,
        };
        let arguments = store.list(arguments).to_vec();
        let mut given = arguments
            .get(..parameters)
            .ok_or(Wrong::Malformed)?
            .to_vec();
        let declared = self.declared_type(work, constructor, instance)?;
        let gives = match store.node(declared) {
            Node::FunctionType { closure, .. } => {
                let count = self.binders(closure);
                if count > parameters && !self.is_proposition(work, type_)? {
                    return Ok(None);
                }
                for _ in parameters..count {
                    let field = self.binder_type_slice(closure, &given).driven(work)?;
                    given.push(store.value(Node::Proof { proposition: field }));
                }
                self.result_slice(closure, &given).driven(work)?
            }
            _ => declared,
        };
        if arguments.len() > parameters {
            let gives = self.weak_head(gives).driven(work)?;
            let Node::Rigid {
                arguments: indices, ..
            } = store.node(gives)
            else {
                return Ok(None);
            };
            let indices = store.list(indices).to_vec();
            if indices.len() != arguments.len() {
                return Ok(None);
            }
            for (one, other) in arguments[parameters..].iter().zip(&indices[parameters..]) {
                if !self.converts(work, *one, *other)? {
                    return Ok(None);
                }
            }
        }
        Ok(Some(given))
    }
}

/// The formers the terms `types` of a block mention, as the block reads
/// them.
fn mentioned_formers(
    reader: Reader<'_, '_>,
    source: crate::values::Source,
    types: &[Term],
) -> Vec<Global> {
    let block = reader.world.source(source);
    let mut found = Vec::new();
    let mut pending: Vec<Term> = types.to_vec();
    while let Some(term) = pending.pop() {
        match block.form(term) {
            Form::Mention(target, site) => {
                let (global, _) = reader.global(source, Instance::OWN, target, site);
                if matches!(
                    reader
                        .world
                        .source(global.source)
                        .declaration(global.member),
                    Some(Declaration::Former { .. })
                ) && !found.contains(&global)
                {
                    found.push(global);
                }
            }
            form => form.parts(|branch| block.branch_form(branch), &mut |part, _| {
                pending.push(part);
            }),
        }
    }
    found
}

/// The rows read in the check of a block, one for each shape: a row's
/// block is the source its values are read from, compared by its address
/// (`values.rs`, `Held`), so every read of a shape reads one block.
#[derive(Default)]
pub(crate) struct Rows {
    of_shape: Filled<Shape, Handle<Row>>,
    rows: Interned<Row>,
}

/// The term of a shape, in a block of its own: a function of the values a
/// row of that shape is read under. Two rows are one where their shapes
/// are, so the row a shape is filled with is the one its interning gives,
/// whoever fills it.
struct Row {
    shape: Shape,
    block: Arc<Block>,
    term: Term,
}

impl PartialEq for Row {
    fn eq(&self, other: &Self) -> bool {
        self.shape == other.shape
    }
}
impl Eq for Row {}
impl Hash for Row {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.shape.hash(state);
    }
}

impl Rows {
    /// The row of `shape`, written where it is first read.
    fn of(&self, shape: Shape) -> &Row {
        let row = self.of_shape.get_or_compute(shape, &mut (), |()| {
            let (block, term) = written(shape);
            Ok::<_, std::convert::Infallible>(self.rows.intern(Row {
                shape,
                block: Arc::new(block),
                term,
            }))
        });
        let Ok(row) = row;
        self.rows.get(row)
    }
}

/// Writes the term of a shape.
fn written(shape: Shape) -> (Block, Term) {
    let mut builder = TermBuilder::new();
    let nothing = builder.tuple_type(&[]);
    let binder = |type_| Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    };
    let given_count = match shape {
        Shape::Fields(count) => count,
        Shape::Over(_, count) => count + 1,
        Shape::BothWays => 2,
    };
    let given: Vec<_> = (0..given_count).map(|_| builder.bind()).collect();
    let body = match shape {
        Shape::Fields(count) => {
            let mut fields = Vec::with_capacity(count as usize);
            for &type_given in &given {
                let type_ = builder.variable(type_given);
                fields.push((builder.bind(), binder(type_)));
            }
            builder.tuple_type(&fields)
        }
        Shape::Over(kind, count) => {
            let mut binders = Vec::with_capacity(count as usize);
            for (index, &family_given) in given.iter().take(count as usize).enumerate() {
                let family = builder.variable(family_given);
                let type_ = if index == 0 {
                    family
                } else {
                    let before: Vec<Term> = binders
                        .iter()
                        .map(|(variable, _)| builder.variable(*variable))
                        .collect();
                    builder.application(family, &before)
                };
                binders.push((builder.bind(), binder(type_)));
            }
            let family = builder.variable(given[count as usize]);
            let all: Vec<Term> = binders
                .iter()
                .map(|(variable, _)| builder.variable(*variable))
                .collect();
            let result = builder.application(family, &all);
            builder.function_type(kind, &binders, result)
        }
        Shape::BothWays => {
            let arrow = |builder: &mut TermBuilder, from, to| {
                let from = builder.variable(from);
                let variable = builder.bind();
                let to = builder.variable(to);
                builder.function_type(Kind::Erased, &[(variable, binder(from))], to)
            };
            let to = arrow(&mut builder, given[0], given[1]);
            let to_field = builder.bind();
            let back = arrow(&mut builder, given[1], given[0]);
            let back_field = builder.bind();
            builder.tuple_type(&[(to_field, binder(to)), (back_field, binder(back))])
        }
    };
    let binders: Vec<_> = given
        .into_iter()
        .map(|variable| (variable, binder(nothing)))
        .collect();
    let function = builder.function(Kind::Erased, &binders, body);
    let (block, kept) = builder
        .freeze_keeping(&[function])
        .expect("the block of a row is closed and whole");
    (block, kept[0])
}
