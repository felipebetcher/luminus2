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

use luminus_structures::Identity as _;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use luminus_structures::{Filled, Handle, Interned};

use luminus_terms::{
    Binder, Block, Declaration, Default, Form, Kind, Known, Stating, Term, TermBuilder,
};

use crate::evaluate::Reader;
use crate::features::properties::class::TypeClass;
use crate::values::{
    AtItsHead, Cast, Closure, Elimination, Environment, Family, FunctionKind, Global, Head,
    Instance, Node, Spine, Value, Values as ValueList, WeakHead,
};
use crate::world::Wrong;
use luminus_rules::{FrozenArray, InRun, waits};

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
    /// `function (x0: b0, x1: b1(x0), ...) -> r(x0, ...)`, of the kind
    /// its reader gives it (`Reader::over`).
    Over(u32),
    /// `(to: function (p: A) -> B, back: function (q: B) -> A)`.
    BothWays,
}

/// A run of the parts of two types of one shape: the two closures, each
/// with the values given before its first binder, and the range of the
/// parts, each by the index of the binder it is after.
type Stretch = ((Closure, ValueList), (Closure, ValueList), (u32, u32));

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
    pub(crate) fn as_equality(self, value: WeakHead) -> Option<Equality> {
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

    /// The type a value of `type_` is read as: its weak head, an `Equal`
    /// read as its row as far as rows open.
    #[waits]
    pub(crate) fn read_type(self, type_: Value) -> Result<WeakHead, Wrong> {
        let mut type_ = self.weak_head(type_).await?;
        while let Some(equality) = self.as_equality(type_) {
            match self.row(equality).await? {
                Some(row) => type_ = self.weak_head(row).await?,
                None => break,
            }
        }
        Ok(type_)
    }

    /// A member `Equal` names (its `Unit` or its `Empty`), mentioned
    /// where the `Equal` of `equality` is.
    #[waits]
    fn known_of(self, equality: Equality, target: luminus_terms::Target) -> Result<Value, Wrong> {
        let (global, instance) =
            self.global(equality.former.0.source, equality.former.1, target, None);
        self.mention(global, instance).await
    }

    /// What an `Equal` stands for, by the head of the type of its sides;
    /// none where it stays as written.
    #[waits]
    pub(crate) fn row(self, equality: Equality) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some(Known::Equal { unit, empty }) = self.known(equality.former.0) else {
            return Err(Wrong::Malformed);
        };
        let of = self.weak_head(equality.of).await?;
        match store.node(of) {
            Node::FunctionType { kind, closure } => {
                return self.pointwise(equality, kind, closure).await.map(Some);
            }
            Node::Sort { class, .. } => {
                if class == Some(luminus_terms::Class::Proposition)
                    || (self.is_proposition(equality.left).await?
                        && self.is_proposition(equality.right).await?)
                {
                    let sides = self.freeze(&[equality.left, equality.right]);
                    return self.shaped(Shape::BothWays, sides).await.map(Some);
                }
                let (left, right) = (
                    self.type_head(equality.left).await?,
                    self.type_head(equality.right).await?,
                );
                if let (Some(left), Some(right)) = (left, right)
                    && left != right
                {
                    return self.known_of(equality, empty).await.map(Some);
                }
                if let (Some(TypeHead::Former(former)), Some(_)) = (left, right)
                    && !matches!(
                        self.declaration(former).await?,
                        Some((Declaration::Former { .. }, _))
                    )
                {
                    return Ok(None);
                }
                return match (left, right) {
                    (Some(_), Some(_)) => {
                        let Some(alike) = self.of_one_shape(equality).await? else {
                            return Ok(None);
                        };
                        // Two function types or tuple types whose binders
                        // hold their values apart by their marks are
                        // apart, which the classes of the binders' types
                        // say; where one is not known, the equality stays.
                        match self.marks_apart(equality.left, equality.right).await? {
                            Some(true) => self.known_of(equality, empty).await.map(Some),
                            Some(false) => Ok(Some(alike)),
                            None => Ok(None),
                        }
                    }
                    _ => Ok(None),
                };
            }
            _ => {}
        }
        if self.is_proposition(of.value()).await? {
            return self.known_of(equality, unit).await.map(Some);
        }
        let node = store.node(of);
        let external = match node {
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } => matches!(
                self.declaration(global).await?,
                Some((Declaration::External { .. }, _))
            ),
            _ => false,
        };
        match node {
            Node::TupleType(closure) => {
                let count = self.binders(closure) as u32;
                self.fields_row(
                    equality,
                    (closure, &[], &[]),
                    count,
                    [equality.left, equality.right],
                )
                .await
                .map(Some)
            }
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let arguments = store.list(arguments);
                if self.known(global) == Some(Known::Natural) {
                    let (left, right) = (
                        self.weak_head(equality.left).await?,
                        self.weak_head(equality.right).await?,
                    );
                    if let (
                        Node::Natural { magnitude: one, .. },
                        Node::Natural {
                            magnitude: other, ..
                        },
                    ) = (store.node(left), store.node(right))
                    {
                        return self
                            .known_of(equality, if one == other { unit } else { empty })
                            .await
                            .map(Some);
                    }
                    // Two numbers that compute to closed ones, read past
                    // the successors each step gives.
                    let closed = {
                        let left = self.own(self.closed_number(left.value()).await?);
                        let right = self.closed_number(right.value()).await?;
                        match (left.as_ref(), right.as_ref()) {
                            (Some(left), Some(right)) => Some(left == right),
                            _ => None,
                        }
                    };
                    if let Some(same) = closed {
                        return self
                            .known_of(equality, if same { unit } else { empty })
                            .await
                            .map(Some);
                    }
                }
                let apart = self.known_of(equality, empty).await?;
                self.row_at_type(equality, (global, instance), arguments, apart)
                    .await
            }
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } if matches!(self.known(global), Some(Known::FixedInteger { .. })) => {
                let word = move |side: WeakHead| match store.node(side) {
                    Node::Word {
                        negative,
                        magnitude,
                        ..
                    } => Some((negative, magnitude)),
                    _ => None,
                };
                let left = self.weak_head(equality.left).await?;
                let right = self.weak_head(equality.right).await?;
                let (left, right) = (word(left), word(right));
                match (left, right) {
                    (Some(left), Some(right)) => self
                        .known_of(equality, if left == right { unit } else { empty })
                        .await
                        .map(Some),
                    _ => self.of_numbers(equality, of).await,
                }
            }
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } if external => {
                // Two float literals are one where their bits are
                // (`language/memory.md`, Floats).
                if matches!(
                    self.known(global),
                    Some(Known::Former {
                        table: Some(luminus_terms::Table::Float),
                        ..
                    })
                ) {
                    let left = self.weak_head(equality.left).await?;
                    let right = self.weak_head(equality.right).await?;
                    return match (self.float_literal(left), self.float_literal(right)) {
                        (Some(left), Some(right)) => {
                            let left = self.weak_head(left).await?;
                            let right = self.weak_head(right).await?;
                            match (self.literal_number(left), self.literal_number(right)) {
                                (Some(one), Some(other)) => self
                                    .known_of(equality, if one == other { unit } else { empty })
                                    .await
                                    .map(Some),
                                _ => Ok(None),
                            }
                        }
                        _ => Ok(None),
                    };
                }
                self.of_view(equality, of).await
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
    #[waits]
    fn marks_apart(self, left: Value, right: Value) -> Result<Option<bool>, Wrong> {
        let store = self.store();
        let (left, right) = (self.weak_head(left).await?, self.weak_head(right).await?);
        let (one, other) = match (store.node(left), store.node(right)) {
            (
                Node::FunctionType { closure: one, .. },
                Node::FunctionType { closure: other, .. },
            )
            | (Node::TupleType(one), Node::TupleType(other)) => (one, other),
            _ => return Ok(Some(false)),
        };
        let count = self.binders(one).min(self.binders(other));
        let marks = move |index| (self.binder_mark(one, index), self.binder_mark(other, index));
        let Some(last) = (0..count).rev().find(|index| {
            let (one, other) = marks(*index);
            one != other
        }) else {
            return Ok(Some(false));
        };
        let (mut one_reader, mut other_reader) = (self, self);
        let mut variables: &[Value] = &[];
        let mut answer = Some(false);
        for index in 0..last + 1 {
            let one_type = self.binder_type(one, variables).await?;
            let other_type = self.binder_type(other, variables).await?;
            let (one_mark, other_mark) = marks(index);
            if one_mark != other_mark {
                let one_class = one_reader.class_at_depth(one_type).await?;
                let other_class = other_reader.class_at_depth(other_type).await?;
                let apart = match (one_class, other_class) {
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
            variables = self.with(variables, variable);
        }
        Ok(answer)
    }

    /// The row of two integers of a fixed type: the equality of their
    /// numbers, `natural` of each where the type is unsigned and `integer`
    /// of each where it is signed or its sign is not known. The member
    /// that reads the number is the one the block states it reads of the
    /// former; none where it states none.
    #[waits]
    fn of_numbers(self, equality: Equality, of: WeakHead) -> Result<Option<Value>, Wrong> {
        let Some((former, _, arguments)) = self
            .applied(of)
            .map(|(former, instance, arguments)| (former, instance, self.freeze(&arguments)))
        else {
            return Ok(None);
        };
        let signed = !matches!(
            self.number_type(of).await?,
            crate::number_values::NumberType::Fixed { signed: false, .. }
        );
        let stating = if signed {
            Stating::IntegerOf
        } else {
            Stating::NaturalOf
        };
        let Some((reads, instance)) = self.world.stated(stating, Some(former)) else {
            return Ok(None);
        };
        let Some(Known::NumberOf { of: system, .. }) = self.known(reads) else {
            return Err(Wrong::NoRule);
        };
        let (system, at) = self.global(reads.source, instance, system, None);
        let system = self.mention(system, at).await?;
        let function = self.mention(reads, instance).await?;
        // `natural(width, x)` and `integer(sign, width, x)`: the arguments
        // of the type, the sign aside where it is unsigned.
        let skipped = usize::from(!signed).min(arguments.len());
        let mut numbers = [equality.left, equality.right];
        for index in 0..2 {
            let given = self.with(&arguments[skipped..], numbers[index]);
            numbers[index] = self.apply(function, given).await?;
        }
        let [left, right] = numbers;
        Ok(Some(self.equal_at(equality.former, system, left, right)))
    }

    /// The row of two values of a declared former with a view into a
    /// number system: the equality of their numbers. The view is the
    /// instance of `View` the block states it reads of the former, at the
    /// arguments of the former; none where it states none, or where the
    /// system is no `Natural` or `Integer`.
    #[waits]
    fn of_view(self, equality: Equality, of: WeakHead) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some((former, _, arguments)) = self
            .applied(of)
            .map(|(former, instance, arguments)| (former, instance, self.freeze(&arguments)))
        else {
            return Ok(None);
        };
        let Some((view, instance)) = self.world.stated(Stating::View, Some(former)) else {
            return Ok(None);
        };
        if !matches!(self.known(view), Some(Known::ViewOf { .. })) {
            return Err(Wrong::NoRule);
        }
        let declared = self.declared_type(view, instance).await?;
        let mut view = self.mention(view, instance).await?;
        let mut type_ = declared;
        if !arguments.is_empty() {
            let Node::FunctionType { closure, .. } = store.node(self.weak_head(declared).await?)
            else {
                return Ok(None);
            };
            type_ = self.result(closure, arguments).await?;
            view = self.apply(view, arguments).await?;
        }
        let type_ = self.weak_head(type_).await?;
        let Some(system) = self
            .rigid_parts(type_)
            .and_then(|(_, _, given)| given.get(1).copied())
        else {
            return Ok(None);
        };
        let system_head = self.weak_head(system).await?;
        if !self.rigid_parts(system_head).is_some_and(|(global, _, _)| {
            matches!(
                self.known(global),
                Some(Known::Natural | Known::Integer { .. })
            )
        }) {
            return Ok(None);
        }
        let number = self.project(view, 0).await?;
        let left = self.apply(number, self.freeze(&[equality.left])).await?;
        let right = self.apply(number, self.freeze(&[equality.right])).await?;
        Ok(Some(self.equal_at(equality.former, system, left, right)))
    }

    /// The row at a function type: under its binders, the equality of
    /// the two sides called on them.
    #[waits]
    fn pointwise(
        self,
        equality: Equality,
        kind: FunctionKind,
        closure: Closure,
    ) -> Result<Value, Wrong> {
        let store = self.store();
        let count = self.binders(closure) as u32;
        let mut parts: &[Value] = &[];
        for index in 0..count {
            parts = self.with(
                parts,
                self.binder_family(closure, ValueList::NONE, index).await?,
            );
        }
        let parts = self.with(
            parts,
            store.family(Family::Pointwise {
                equal: equality.former,
                closure,
                left: equality.left,
                right: equality.right,
            }),
        );
        self.over(kind, count, parts).await
    }

    /// The row `Shape::Over(count)` given `parts`, a function type of
    /// `kind`: the kind is the value's, as a row is of no block that has
    /// sites.
    #[waits]
    fn over(self, kind: FunctionKind, count: u32, parts: &'w [Value]) -> Result<Value, Wrong> {
        let value = self.shaped(Shape::Over(count), parts).await?;
        let value = self.weak_head(value).await?;
        let Node::FunctionType { closure, .. } = self.store().node(value) else {
            return Err(Wrong::Malformed);
        };
        Ok(self.store().value(Node::FunctionType { kind, closure }))
    }

    /// The type of the binder `index` of `closure` after `given`, as the
    /// row of a shape reads it: the type itself for the first binder past
    /// those given, and a function of the binders before it for any
    /// other.
    #[waits]
    fn binder_family(self, closure: Closure, given: ValueList, index: u32) -> Result<Value, Wrong> {
        let store = self.store();
        if index as usize == store.list(given).len() {
            return self.binder_type(closure, store.list(given)).await;
        }
        Ok(store.family(Family::Binder {
            closure,
            given,
            index,
        }))
    }

    /// A function no term writes, applied.
    #[waits]
    pub(crate) fn family_applied<'a>(
        self,
        family: Family,
        arguments: &'a [Value],
    ) -> Result<Value, Wrong> {
        let store = self.store();
        match family {
            Family::Binder {
                closure,
                given,
                index,
            } => {
                let before = self.joined(store.list(given), arguments);
                if before.len() != index as usize {
                    return Err(Wrong::Malformed);
                }
                self.binder_type(closure, before).await
            }
            Family::Pointwise {
                equal,
                closure,
                left,
                right,
            } => {
                let result = self.result(closure, arguments).await?;
                let left = self.apply(left, arguments).await?;
                let right = self.apply(right, arguments).await?;
                Ok(self.equal_at(equal, result, left, right))
            }
            Family::Part {
                equal,
                sort,
                left,
                right,
                index,
            } => {
                let (one, other) = self.parts_at(left, right, arguments, index).await?;
                Ok(self.equal_at(equal, sort, one, other))
            }
        }
    }

    /// The part `index` of two types of one shape, the left one at
    /// `arguments` as its binders before it and the right one at them
    /// cast, each binder from its own type to the other's.
    #[waits]
    fn parts_at<'a>(
        self,
        (left, left_given): (Closure, ValueList),
        (right, right_given): (Closure, ValueList),
        arguments: &'a [Value],
        index: u32,
    ) -> Result<(Value, Value), Wrong> {
        let store = self.store();
        let mut ones = store.list(left_given);
        let mut others = store.list(right_given);
        for &argument in arguments {
            let from = self.binder_type(left, ones).await?;
            let to = self.binder_type(right, others).await?;
            ones = self.with(ones, argument);
            others = self.with(others, self.cast(from, to, argument));
        }
        if ones.len() != index as usize {
            return Err(Wrong::Malformed);
        }
        if index as usize == self.binders(left) {
            return Ok((
                self.result(left, ones).await?,
                self.result(right, others).await?,
            ));
        }
        Ok((
            self.binder_type(left, ones).await?,
            self.binder_type(right, others).await?,
        ))
    }

    /// The head of a type, for two types of two heads.
    #[waits]
    fn type_head(self, type_: Value) -> Result<Option<TypeHead>, Wrong> {
        let type_ = self.weak_head(type_).await?;
        if self.is_proposition(type_.value()).await? {
            return Ok(None);
        }
        let node = self.store().node(type_);
        let external = match node {
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } => matches!(
                self.declaration(global).await?,
                Some((Declaration::External { .. }, _))
            ),
            _ => false,
        };
        Ok(match node {
            Node::FunctionType { kind, closure } => Some(TypeHead::Function(
                self.kind(kind).await?,
                self.binders(closure),
            )),
            Node::TupleType(closure) => Some(TypeHead::Tuple(self.binders(closure))),
            Node::Rigid { global, .. } => Some(TypeHead::Former(global)),
            Node::Waits {
                head: Head::Global(global, _),
                ..
            } if external => Some(TypeHead::Former(global)),
            _ => None,
        })
    }

    /// The row of the equality of two types of one head: for each binder
    /// of two function types and for their results, for each field of two
    /// tuple types, for each field of each constructor of one `type` at
    /// two runs of arguments, the equality of the two parts under the
    /// parts before it. None for two applications of a declared former.
    #[waits]
    fn of_one_shape(self, equality: Equality) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let left = self.weak_head(equality.left).await?;
        let right = self.weak_head(equality.right).await?;
        let mut stretches: &[Stretch] = &[];
        match (store.node(left), store.node(right)) {
            (
                Node::FunctionType { closure: one, .. },
                Node::FunctionType { closure: other, .. },
            ) => {
                let count = self.binders(one) as u32;
                stretches = self.with(
                    stretches,
                    (
                        (one, ValueList::NONE),
                        (other, ValueList::NONE),
                        (0, count + 1),
                    ),
                );
            }
            (Node::TupleType(one), Node::TupleType(other)) => {
                let count = self.binders(one) as u32;
                stretches = self.with(
                    stretches,
                    ((one, ValueList::NONE), (other, ValueList::NONE), (0, count)),
                );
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
                let Some((Declaration::Former { parameters, .. }, _)) =
                    self.declaration(global).await?
                else {
                    return Ok(None);
                };
                let block = self.world.source(global.source);
                let given = move |arguments: ValueList| {
                    let arguments = store.list(arguments);
                    store.values(&arguments[..(parameters as usize).min(arguments.len())])
                };
                for member in block.constructors(global.member) {
                    let constructor = Global {
                        source: global.source,
                        member: *member,
                    };
                    let one = self.declared_type(constructor, one_instance).await?;
                    let one = self.weak_head(one).await?;
                    let other = self.declared_type(constructor, other_instance).await?;
                    let other = self.weak_head(other).await?;
                    let (
                        Node::FunctionType { closure: one, .. },
                        Node::FunctionType { closure: other, .. },
                    ) = (store.node(one), store.node(other))
                    else {
                        continue;
                    };
                    let count = self.binders(one) as u32;
                    stretches = self.with(
                        stretches,
                        (
                            (one, given(one_arguments)),
                            (other, given(other_arguments)),
                            (parameters, count),
                        ),
                    );
                }
            }
            _ => return Ok(None),
        }
        let mut parts = FrozenArray::new();
        for &((left, left_given), (right, right_given), (start, end)) in stretches {
            let first = store.list(left_given).len() as u32;
            for index in start..end {
                if index == first {
                    let (one, other) = self
                        .parts_at((left, left_given), (right, right_given), &[], index)
                        .await?;
                    parts = parts.push(
                        self,
                        self.equal_at(equality.former, equality.of, one, other),
                    );
                    continue;
                }
                let mut over: &[Value] = &[];
                for binder in first..index {
                    over = self.with(over, self.binder_family(left, left_given, binder).await?);
                }
                let over = self.with(
                    over,
                    store.family(Family::Part {
                        equal: equality.former,
                        sort: equality.of,
                        left: (left, left_given),
                        right: (right, right_given),
                        index,
                    }),
                );
                parts = parts.push(
                    self,
                    self.over(FunctionKind::Is(Kind::Erased), index - first, over)
                        .await?,
                );
            }
        }
        self.shaped(Shape::Fields(parts.len() as u32), parts.read())
            .await
            .map(Some)
    }

    /// The row of an equality at a `type`, by how its two sides are
    /// written.
    #[waits]
    fn row_at_type(
        self,
        equality: Equality,
        (former, instance): (Global, Instance),
        arguments: &'w [Value],
        empty: Value,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some((Declaration::Former { parameters, .. }, _)) = self.declaration(former).await?
        else {
            return Ok(None);
        };
        let parameters = parameters as usize;
        let block = self.world.source(former.source);
        let left = self.as_written(former, equality.left).await?;
        let right = self.as_written(former, equality.right).await?;
        // Two classes of a quotient are equal where their values are
        // equivalent; a class is no record, so nothing else is read of
        // one.
        if let Some(Known::Quotient { equivalent }) = self.known(former) {
            let (Some((_, left)), Some((_, right))) = (left, right) else {
                return Ok(None);
            };
            let (Some(one), Some(other)) = (
                store.list(left).get(parameters),
                store.list(right).get(parameters),
            ) else {
                return Err(Wrong::Malformed);
            };
            let (equivalent, at) = self.global(former.source, instance, equivalent, None);
            let given = {
                let mut given = arguments[..parameters.min(arguments.len())].to_vec();
                given.extend([*one, *other]);
                self.freeze(&given)
            };
            return Ok(Some(self.constructed(equivalent, at, given).await?));
        }
        let constructors = block.constructors(former.member);
        let number = match (left, right) {
            (Some((one, _)), Some((other, _))) if one != other => return Ok(Some(empty)),
            (Some((one, _)), Some(_)) => one,
            _ if constructors.len() == 1 => {
                if left.is_none() && right.is_none() && self.reaches_itself(former).await? {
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
        let declared = self.declared_type(constructor, instance).await?;
        let declared = self.weak_head(declared).await?;
        let closure = match store.node(declared) {
            Node::FunctionType { closure, .. } if self.binders(closure) > parameters => closure,
            // A constructor with no field: the two sides are one.
            _ => {
                let Some(Known::Equal { unit, .. }) = self.known(equality.former.0) else {
                    return Err(Wrong::Malformed);
                };
                let (unit, at) =
                    self.global(equality.former.0.source, equality.former.1, unit, None);
                return self.mention(unit, at).await.map(Some);
            }
        };
        let count = (self.binders(closure) - parameters) as u32;
        let given = &arguments[..parameters.min(arguments.len())];
        let values = |written: Option<(u32, ValueList)>, value| match written {
            Some((_, arguments)) => store.value(Node::Tuple(
                store.values(store.list(arguments).get(parameters..).unwrap_or(&[])),
            )),
            None => value,
        };
        let sides = [values(left, equality.left), values(right, equality.right)];
        self.fields_row(equality, (closure, given, given), count, sides)
            .await
            .map(Some)
    }

    /// A side of an equality at `former` as written: the number of the
    /// constructor of `former` it is written with, and its arguments.
    #[waits]
    fn as_written(self, former: Global, side: Value) -> Result<Option<(u32, ValueList)>, Wrong> {
        let side = self.weak_head(side).await?;
        let store = self.store();
        let Some((constructor, arguments)) = self
            .rigid_parts(side)
            .map(|(constructor, _, arguments)| (constructor, store.values(&arguments)))
        else {
            return Ok(None);
        };
        Ok(match self.declaration_whole(constructor).await? {
            Some((
                Declaration::Constructor {
                    former: of, number, ..
                },
                _,
            )) if constructor.source == former.source && of == former.member => {
                Some((number, arguments))
            }
            _ => None,
        })
    }

    /// The row of the fields of a tuple type or of a constructor: for
    /// each field, the `Equal`, at the type the field has under the
    /// fields of the right side, of the field of the left side cast there
    /// and of the field of the right side. A side written is the tuple of
    /// its fields; any other is read by its projections, by eta.
    #[waits]
    fn fields_row(
        self,
        equality: Equality,
        (closure, left_given, right_given): (Closure, &'w [Value], &'w [Value]),
        count: u32,
        [left, right]: [Value; 2],
    ) -> Result<Value, Wrong> {
        let mut ones = FrozenArray::of(self, left_given);
        let mut others = FrozenArray::of(self, right_given);
        let mut parts = FrozenArray::new();
        for field in 0..count {
            let one = self.project(left, field).await?;
            let other = self.project(right, field).await?;
            let before = self.binder_type(closure, ones.read()).await?;
            let after = self.binder_type(closure, others.read()).await?;
            // A cast that is not needed: a "no" makes a cast, which opens
            // where the two types convert.
            let seen = if before.identical(&after) {
                one
            } else {
                self.cast(before, after, one)
            };
            parts = parts.push(self, self.equal_at(equality.former, after, seen, other));
            ones = ones.push(self, one);
            others = others.push(self, other);
        }
        self.shaped(Shape::Fields(count), parts.read()).await
    }

    /// Whether a `type` reaches itself through the types of the fields of
    /// its constructors. O(the formers its fields mention, each once).
    #[waits]
    fn reaches_itself(self, former: Global) -> Result<bool, Wrong> {
        let mut seen = FrozenArray::of(self, &[former]);
        let mut next = 0;
        while next < seen.len() {
            let at = seen.read()[next];
            next += 1;
            for &member in self.world.source(at.source).constructors(at.member) {
                let constructor = Global {
                    source: at.source,
                    member,
                };
                let Some((declaration, source)) = self.declaration_whole(constructor).await? else {
                    continue;
                };
                let mentioned = {
                    let fields = match self.world.source(source).form(declaration.type_()) {
                        Form::FunctionType { binders, .. } => (0..binders.len())
                            .map(|index| binders.get(index).type_)
                            .collect::<Vec<_>>(),
                        _ => Vec::new(),
                    };
                    self.freeze(&mentioned_members(self, at.source, &fields))
                };
                for &global in mentioned {
                    if !matches!(
                        self.declaration_whole(global).await?,
                        Some((Declaration::Former { .. }, _))
                    ) {
                        continue;
                    }
                    if global == former {
                        return Ok(true);
                    }
                    if !seen.read().contains(&global) {
                        seen = seen.push(self, global);
                    }
                }
            }
        }
        Ok(false)
    }

    /// A row of a shape, read under `values`.
    #[waits]
    fn shaped(self, shape: Shape, values: &'w [Value]) -> Result<Value, Wrong> {
        let row = self.world.rows.of(shape);
        let source = self.store().source(&row.block);
        let function = self
            .evaluate(source, Instance::OWN, Environment::EMPTY, row.term)
            .await?;
        self.apply(function, values).await
    }

    /// A value of `from` seen at `to`, as its rules open it where the
    /// head of the value is read.
    pub(crate) fn cast(self, from: Value, to: Value, value: Value) -> Value {
        self.store().value(Node::Waits {
            head: Head::Cast(Cast { from, to, value }).into(),
            spine: Spine::NONE,
        })
    }

    /// A cast given the eliminations of `spine`, opened by the rules of a
    /// cast: none where it waits.
    #[waits]
    pub(crate) fn cast_opened(self, cast: Cast, spine: Spine) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let eliminations = self.freeze(&store.eliminations(spine));
        let from = self.weak_head(cast.from).await?;
        let to = self.weak_head(cast.to).await?;
        // Two function types cast one to the other where their kinds are
        // one.
        let kinds = match (store.node(from), store.node(to)) {
            (Node::FunctionType { kind: one, .. }, Node::FunctionType { kind: other, .. }) => {
                Some((one, other))
            }
            _ => None,
        };
        let kinds_one = match kinds {
            Some((one, other)) => {
                let one = self.kind(one).await?;
                let other = self.kind(other).await?;
                one == other
            }
            None => false,
        };
        let mut used = 0;
        let mut opened = None;
        if self.converts(from.value(), to.value()).await? {
            opened = Some(cast.value);
        } else {
            match (store.node(from), store.node(to)) {
                (Node::Sort { .. }, Node::Sort { .. }) => opened = Some(cast.value),
                (Node::TupleType(one), Node::TupleType(other)) => {
                    opened = self.cast_fields(one, other, cast.value).await?;
                }
                (
                    Node::FunctionType { closure: one, .. },
                    Node::FunctionType { closure: other, .. },
                ) if kinds_one => {
                    if let Some(&Elimination::Apply(arguments)) = eliminations.first() {
                        opened = self
                            .cast_called((one, other), cast.value, store.list(arguments))
                            .await?;
                        used = usize::from(opened.is_some());
                    }
                }
                (Node::Rigid { .. }, Node::Rigid { .. }) => {
                    opened = self.cast_constructor((from, to), cast.value).await?;
                }
                _ => {}
            }
        }
        if opened.is_none() && self.is_proposition(to.value()).await? {
            opened = Some(cast.value);
        }
        match opened {
            Some(value) => self.eliminate(value, &eliminations[used..]).await.map(Some),
            None => Ok(None),
        }
    }

    /// A cast between two tuple types: field by field, each from its type
    /// under the fields before it to its type under those fields cast.
    #[waits]
    fn cast_fields(self, from: Closure, to: Closure, value: Value) -> Result<Option<Value>, Wrong> {
        let count = self.binders(from);
        if count != self.binders(to) {
            return Ok(None);
        }
        let mut ones = FrozenArray::new();
        let mut others = FrozenArray::new();
        for field in 0..count {
            let source = self.binder_type(from, ones.read()).await?;
            let target = self.binder_type(to, others.read()).await?;
            let projected = self.project(value, field as u32).await?;
            ones = ones.push(self, projected);
            others = others.push(self, self.cast(source, target, projected));
        }
        let store = self.store();
        Ok(Some(store.value(Node::Tuple(store.values(&others)))))
    }

    /// A cast between two function types, called: each argument cast
    /// back, the function called, and its result cast forward.
    #[waits]
    fn cast_called(
        self,
        (from, to): (Closure, Closure),
        value: Value,
        arguments: &'w [Value],
    ) -> Result<Option<Value>, Wrong> {
        let count = self.binders(from);
        if count != self.binders(to) || count != arguments.len() {
            return Ok(None);
        }
        let mut back: &[Value] = &[];
        for position in 0..arguments.len() {
            let source = self.binder_type(from, back).await?;
            let target = self.binder_type(to, &arguments[..position]).await?;
            back = self.with(back, self.cast(target, source, arguments[position]));
        }
        let source = self.result(from, back).await?;
        let target = self.result(to, arguments).await?;
        let called = self.apply(value, back).await?;
        Ok(Some(self.cast(source, target, called)))
    }

    /// A cast between two applications of one `type`, on a value written
    /// with a constructor or a record read by eta: the constructor at the
    /// parameters of the second type, each field cast, where the type the
    /// constructor then gives converts with the second type.
    #[waits]
    fn cast_constructor(
        self,
        (from, to): (WeakHead, WeakHead),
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
        let Some((Declaration::Former { parameters, .. }, _)) = self.declaration(former).await?
        else {
            return Ok(None);
        };
        let parameters = parameters as usize;
        let block = self.world.source(former.source);
        let (from_arguments, to_arguments) = (store.list(from_arguments), store.list(to_arguments));
        let value = self.weak_head(value).await?;
        let parts = self
            .rigid_parts(value)
            .map(|(constructor, _, arguments)| (constructor, self.freeze(&arguments)));
        let written = match parts {
            Some((constructor, arguments)) => {
                let declared = self.declaration_whole(constructor).await?;
                matches!(
                    declared,
                    Some((Declaration::Constructor { former: of, .. }, _))
                        if constructor.source == former.source && of == former.member
                )
                .then(|| {
                    (
                        constructor,
                        self.freeze(arguments.get(parameters..).unwrap_or(&[])),
                    )
                })
            }
            None => None,
        };
        let (constructor, fields) = match written {
            Some(written) => written,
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
                    || self.converts(from.value(), to.value()).await?
                {
                    return Ok(None);
                }
                let count = self
                    .declared_binders(constructor)
                    .await?
                    .unwrap_or(0)
                    .saturating_sub(parameters);
                let mut fields: &[Value] = &[];
                for field in 0..count {
                    fields = self.with(fields, self.project(value.value(), field as u32).await?);
                }
                (constructor, fields)
            }
        };
        let to_parameters = to_arguments.get(..parameters).ok_or(Wrong::Malformed)?;
        let from_parameters = from_arguments.get(..parameters).ok_or(Wrong::Malformed)?;
        let declared = self.declared_type(constructor, instance).await?;
        let to_declared = self.declared_type(constructor, to_instance).await?;
        let mut ones = FrozenArray::of(self, from_parameters);
        let mut others = FrozenArray::of(self, to_parameters);
        let declared = self.weak_head(declared).await?;
        let to_declared = self.weak_head(to_declared).await?;
        let gives = match (store.node(declared), store.node(to_declared)) {
            (
                Node::FunctionType { closure: one, .. },
                Node::FunctionType { closure: other, .. },
            ) => {
                if self.binders(one) != parameters + fields.len() {
                    return Err(Wrong::Malformed);
                }
                for &field in fields {
                    let source = self.binder_type(one, ones.read()).await?;
                    let target = self.binder_type(other, others.read()).await?;
                    ones = ones.push(self, field);
                    others = others.push(self, self.cast(source, target, field));
                }
                self.result(other, others.read()).await?
            }
            _ => to_declared.value(),
        };
        // An index is what the constructor says it is: the constructor
        // stands at the second type only where the type it gives there
        // is that type.
        if to_arguments.len() > parameters && !self.converts(gives, to.value()).await? {
            return Ok(None);
        }
        Ok(Some(
            self.constructed(constructor, to_instance, others.read())
                .await?,
        ))
    }

    /// The arguments a `match` on `scrutinee` takes the branch of the one
    /// constructor of its type at (`language/theory.md`, Indexed types):
    /// where the type is a `type` of one constructor that has no field or
    /// is a proposition, once the indices convert, whatever the value
    /// is. Its fields are then proofs of what they state.
    #[waits]
    pub(crate) fn taken_by_its_type<Read>(
        self,
        scrutinee: AtItsHead<Read>,
    ) -> Result<Option<Vec<Value>>, Wrong> {
        let store = self.store();
        if !matches!(
            store.node(scrutinee),
            Node::Waits { .. } | Node::Proof { .. }
        ) {
            return Ok(None);
        }
        let scrutinee = scrutinee.value();
        let Some(type_) = self.type_of(scrutinee).await? else {
            return Ok(None);
        };
        let type_ = self.weak_head(type_).await?;
        let Node::Rigid {
            global: former,
            instance,
            arguments,
        } = store.node(type_)
        else {
            return Ok(None);
        };
        let Some((Declaration::Former { parameters, .. }, _)) = self.declaration(former).await?
        else {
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
        let arguments = store.list(arguments);
        let mut given: &[Value] = arguments.get(..parameters).ok_or(Wrong::Malformed)?;
        let declared = self.declared_type(constructor, instance).await?;
        let declared = self.weak_head(declared).await?;
        let gives = match store.node(declared) {
            Node::FunctionType { closure, .. } => {
                let count = self.binders(closure);
                if count > parameters && !self.is_proposition(type_.value()).await? {
                    return Ok(None);
                }
                for _ in parameters..count {
                    let field = self.binder_type(closure, given).await?;
                    given = self.with(given, store.value(Node::Proof { proposition: field }));
                }
                self.result(closure, given).await?
            }
            _ => declared.value(),
        };
        if arguments.len() > parameters {
            let gives = self.weak_head(gives).await?;
            let Node::Rigid {
                arguments: indices, ..
            } = store.node(gives)
            else {
                return Ok(None);
            };
            let indices = store.list(indices);
            if indices.len() != arguments.len() {
                return Ok(None);
            }
            for index in parameters..arguments.len() {
                if !self.converts(arguments[index], indices[index]).await? {
                    return Ok(None);
                }
            }
        }
        Ok(Some(given.to_vec()))
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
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
}

/// The members the terms `types` of a block mention, as the block reads
/// them, each once.
fn mentioned_members<R: Copy>(
    reader: Reader<'_, '_, R>,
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
                if !found.contains(&global) {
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
        Shape::Over(count) => count + 1,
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
        Shape::Over(count) => {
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
            builder.function_type(Kind::Erased, &binders, result)
        }
        Shape::BothWays => {
            let arrow = |builder: &mut TermBuilder, from, to| {
                let from = builder.variable(from);
                let variable = builder.bind();
                let to = builder.variable(to);
                builder.function_type(Kind::Erased, &[(variable, binder(from))], to)
            };
            // Its fields are named as the language writes the row,
            // `(to: ..., back: ...)`, so a path reads them by name.
            let named = |builder: &mut TermBuilder, type_, text| Binder {
                name: Some(builder.name(text)),
                ..binder(type_)
            };
            let to = arrow(&mut builder, given[0], given[1]);
            let to_field = builder.bind();
            let back = arrow(&mut builder, given[1], given[0]);
            let back_field = builder.bind();
            let to = named(&mut builder, to, "to");
            let back = named(&mut builder, back, "back");
            builder.tuple_type(&[(to_field, to), (back_field, back)])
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
