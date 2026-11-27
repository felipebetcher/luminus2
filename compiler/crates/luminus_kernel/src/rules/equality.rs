//! `Equal`, `cast` and `ap` (`language/theory.md`, Conversion and
//! equality): the rules of typing of a `cast` and of an `ap`, and what an
//! `Equal` stands for by the head of the type of its two sides.
//!
//! `Equal(T, a, b)` is the former a block states to be `Equal`
//! (`known.rs`), and stays that former as a value: a `match` on a proof
//! of it refines as on any `type` with an index, and two equalities are
//! compared as written first. Where a rule needs more, `row` opens it:
//! the proposition it stands for by the head of `T`, as CIC^obs computes
//! an equality (Pujet and Tabareau, POPL 2022, figure 4; TOPLAS 2025,
//! section 4).

//!
//! | `T` | `Equal(a, b)` stands for |
//! |---|---|
//! | a proposition | `Unit` |
//! | a function type | under its binders, the equality of `a` and `b` called on them |
//! | a sort, `a` and `b` propositions | `(to: function (p: a) -> b, back: function (q: b) -> a)` |
//! | a tuple type | the tuple of the equalities of the fields |
//! | a `type`, both written with one constructor | the tuple of the equalities of its fields |
//! | a `type` of one constructor | the same, a side not written read by its fields |
//! | a `type`, written with two constructors | `Empty` |
//! | a float type, two float literals | `Unit` where their bits are one, `Empty` otherwise (`floats.rs`) |
//! | a quotient, both written as classes | `Equivalent` of the two values |
//! | a sort, two types of two heads | `Empty` |
//! | a sort, two function types or two tuple types whose binders hold their values otherwise, both classes known (`Check::marks_apart`) | `Empty` |
//! | a sort, two function types of one kind and one count | a tuple: for each binder and for the result, the equality of the two types |
//! | a sort, two tuple types of one length | a tuple: for each field, the equality of the two types |
//! | a sort, one `type` at two runs of arguments | a tuple: for each field of each constructor, the equality of the two types |
//!
//! A field is equal to a field at the type it has under the fields of
//! the second side: the field of the first side is cast there, and the
//! cast is its value wherever the two types convert (`cast.rs`). Any
//! other equality stays as written, and two such are compared by their
//! arguments: one side that waits at a `type` of several constructors,
//! and two applications of a declared former, which unification takes
//! apart. Where neither side of an equality at a `type` of one
//! constructor is written and the type reaches itself through its
//! fields, the row is not opened: it would open for ever, as eta for
//! such a record would (Lean, `is_non_rec_structure`; Agda,
//! `isSingletonRecord`).
//!
//! The field of the left side is cast to the type of the field under the
//! right side's fields before it, except where the two types are one as
//! written: a cast between two types that are one is its value, so a
//! field whose type reads no field before it is held as it is, and the
//! rows of a value many constructors deep hold no cast inside a cast.
//!
//! A row that is a type of its own is that type as a value. A row over
//! the binders of the function type, or over the fields, is no value: it
//! is a telescope over those binders that gives the types of the row
//! (`RowNode`), so the rules of a call, of a function, of a tuple and of
//! a field read a proof with nothing more, and conversion compares it
//! binder by binder.
//!
//! **Two types of one shape.** The equality of the type of a binder is
//! under the binders before it: a type that is those binders of the
//! first type, then the `Equal` of the two types, the second read with
//! the binders cast (`RowNode::Over`, `Value::Over`). No term writes
//! that type, so it is a value of its own, which the telescope reads as
//! a function type. This is how CIC^obs compares two dependent products
//! (Pujet and Tabareau, POPL 2022, figure 4) and two applications of
//! one inductive type, by the types of the fields of each constructor
//! and never by the parameters (TOPLAS 2025, section 4.2). A `type`
//! stands at the level of its fields, so a former made injective in a
//! parameter through a field stands above that parameter.
//!
//! A `type` that holds itself gives a row that holds the equality it is
//! the row of. Rows are opened one level at a time, and conversion
//! answers that two equalities it is already comparing are one where it
//! meets them again inside their own rows (`convert.rs`): the rows are
//! unfoldings, so two equalities are one where no finite depth tells
//! them apart.
//!
//! Time: O(the binders or the fields of the head of `T`) for each
//! opening. Space: one type for each field. What bounds it: a row holds
//! equalities at the types of the parts of `T`, or of the fields of a
//! side that is written.

use std::sync::{Arc, Mutex, OnceLock};

use luminus_terms::{
    Binder, Block, Declaration, Default, Kind, Known, Read, Stating, Term, TermBuilder,
};

use crate::rules::check::Check;
use crate::rules::parts::{PartAt, PartStep, Parts};
use crate::rules::run::{Conversion, Part, Refusal, Run, Wrong};
use crate::rules::typed::{Over, Typed};
use crate::rules::typing::Telescope;
use crate::rules::undecided::Difference;
use crate::rules::value::{
    Arguments, Environment, Global, Head, LiteralNode, RigidNode, RowNode, Value,
};

type Answer<T> = Result<T, Wrong>;
type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A side of an equality at a record, read by its fields.
#[derive(Clone, Copy, Debug)]
enum Side<U> {
    /// Written with the constructor: its arguments, the first so many
    /// being the parameters of the type.
    Written(Arguments, u32),
    /// Read by its fields, from that one on.
    Fields(Value<U>, u32),
}

/// The head of a type that is no proposition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TypeHead {
    Function(Kind, usize),
    Tuple(usize),
    /// A former, by the address of its block, zero for the block in
    /// work, and its member.
    Former(usize, luminus_terms::Member),
}

/// An `Equal` taken apart: the former alone, as it was mentioned, the
/// type of the two sides, and the two sides.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Equality<U> {
    pub(crate) former: RigidNode,
    pub(crate) of: Value<U>,
    pub(crate) left: Value<U>,
    pub(crate) right: Value<U>,
}

/// The value of a name the rules know, mentioned where an equality is.
type KnownValue<'a, 's, R> =
    dyn Fn(&mut Check<'s, R>, luminus_terms::Target) -> Answer<Value<<R as Run<'s>>::Unknown>> + 'a;

/// How two values are compared, for whoever compares two telescopes,
/// with what an answer that they differ holds (`undecided.rs`).
pub(crate) type Compare<'a, 's, R, A> = dyn FnMut(
        &mut Check<'s, R>,
        Value<<R as Run<'s>>::Unknown>,
        Value<<R as Run<'s>>::Unknown>,
    ) -> Answer<Conversion<<R as Run<'s>>::Unknown, A>>
    + 'a;

/// What an `Equal` stands for.
#[derive(Debug)]
pub(crate) enum Row<U> {
    /// A type of its own.
    Type(Value<U>),
    /// Under the binders of a function type, an equality.
    Pointwise(Telescope),
    /// A tuple of equalities: its fields, after so many binders that are
    /// given.
    Fields(Telescope, u32),
}

/// A block the rules made for the process, and a term of it.
type OwnBlock = &'static (Arc<Block>, Term);

/// A tuple type of that many fields with no names, whose types a row
/// gives: one block for each count, made once for the process.
fn fields_with_no_name(count: usize) -> OwnBlock {
    static MADE: Mutex<Vec<Option<OwnBlock>>> = Mutex::new(Vec::new());
    let mut made = MADE
        .lock()
        .expect("no thread panics while it holds the tuples");
    if made.len() <= count {
        made.resize(count + 1, None);
    }
    let own: OwnBlock = made[count].get_or_insert_with(|| {
        let mut builder = TermBuilder::new();
        let nothing = builder.tuple_type(&[]);
        let fields: Vec<_> = (0..count)
            .map(|_| {
                let field = Binder {
                    type_: nothing,
                    name: None,
                    mark: None,
                    constant: false,
                    default: Default::Written,
                };
                (builder.bind(), field)
            })
            .collect();
        let tuple = builder.tuple_type(&fields);
        let member = builder.reserve();
        builder.define(member, nothing, tuple);
        let block = builder
            .freeze()
            .expect("the block of a tuple type is closed and whole");
        let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
            unreachable!("the member was defined");
        };
        Box::leak(Box::new((Arc::new(block), body)))
    });
    own
}

/// The types the rows write that no block of a program holds: for two
/// types `A` and `B`, `(to: function (p: A) -> B, back: function (q: B)
/// -> A)`. One block for the process, made once.
fn both_ways() -> &'static (Arc<Block>, Term) {
    static BOTH_WAYS: OnceLock<(Arc<Block>, Term)> = OnceLock::new();
    BOTH_WAYS.get_or_init(|| {
        let mut builder = TermBuilder::new();
        let nothing = builder.tuple_type(&[]);
        let binder = |builder: &mut TermBuilder, name: &str, type_| Binder {
            type_,
            name: Some(builder.name(name)),
            mark: None,
            constant: false,
            default: Default::Written,
        };
        let first = builder.bind();
        let second = builder.bind();
        let arrow = |builder: &mut TermBuilder, field: &str, name: &str, from, to| {
            let from = builder.variable(from);
            let variable = builder.bind();
            let to = builder.variable(to);
            let binder = binder(builder, name, from);
            let arrow = builder.function_type(Kind::Erased, &[(variable, binder)], to);
            binder_of(builder, field, arrow)
        };
        fn binder_of(builder: &mut TermBuilder, name: &str, type_: Term) -> Binder {
            Binder {
                type_,
                name: Some(builder.name(name)),
                mark: None,
                constant: false,
                default: Default::Written,
            }
        }
        let to = arrow(&mut builder, "to", "p", first, second);
        let to_field = builder.bind();
        let back = arrow(&mut builder, "back", "q", second, first);
        let back_field = builder.bind();
        let both = builder.tuple_type(&[(to_field, to), (back_field, back)]);
        let binders = [
            (first, binder(&mut builder, "A", nothing)),
            (second, binder(&mut builder, "B", nothing)),
        ];
        let function = builder.function(Kind::Erased, &binders, both);
        let member = builder.reserve();
        builder.define(member, nothing, function);
        let block = builder
            .freeze()
            .expect("the block of the rows is closed and whole");
        let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
            unreachable!("the member was defined");
        };
        (Arc::new(block), body)
    })
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// What a type that is an `Equal` stands for; none for any other
    /// type, and for an equality that stays as written.
    pub(crate) fn row_of_type(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Answer<Option<Row<R::Unknown>>> {
        match self.equality(type_)? {
            Some(equality) => self.row(equality),
            None => Ok(None),
        }
    }

    /// What an `Equal` stands for, by the head of the type of its sides.
    pub(crate) fn row(
        &mut self,
        equality: Equality<R::Unknown>,
    ) -> Answer<Option<Row<R::Unknown>>> {
        self.nested(|check| check.row_by_head(equality))
    }

    fn row_by_head(&mut self, equality: Equality<R::Unknown>) -> Answer<Option<Row<R::Unknown>>> {
        let Some(Known::Equal { unit, empty }) = self.known_name(equality.former.global()) else {
            return Err(Wrong::Malformed);
        };
        let known = |check: &mut Self, target| -> Answer<Value<R::Unknown>> {
            let global = check.companion(equality.former.global(), target)?;
            check.known_value(global, equality.former.mention.reading())
        };
        let of = self.weak_head(equality.of)?;
        if self.is_proposition(of)? {
            return Ok(Some(Row::Type(known(self, unit)?)));
        }
        match of {
            Value::FunctionType(over) => {
                let telescope = self.telescope_of(over)?;
                let row = RowNode::Pointwise {
                    former: equality.former,
                    left: equality.left,
                    right: equality.right,
                };
                Ok(Some(Row::Pointwise(
                    self.telescope_with_row(telescope, row),
                )))
            }
            Value::Sort(..) => {
                if self.is_proposition(equality.left)? && self.is_proposition(equality.right)? {
                    return Ok(Some(Row::Type(
                        self.both_ways(equality.left, equality.right)?,
                    )));
                }
                let (left, right) = (
                    self.type_head(equality.left)?,
                    self.type_head(equality.right)?,
                );
                match (left, right) {
                    (Some(left), Some(right)) if left != right => {
                        Ok(Some(Row::Type(known(self, empty)?)))
                    }
                    (Some(_), Some(_)) => {
                        match self.binders_apart(equality.left, equality.right)? {
                            Some(true) => Ok(Some(Row::Type(known(self, empty)?))),
                            Some(false) => self.row_of_one_shape(equality),
                            None => Ok(None),
                        }
                    }
                    _ => Ok(None),
                }
            }
            Value::TupleType(fields) => {
                let count = self.telescope_of(fields)?.count();
                let sides = [equality.left, equality.right].map(|side| Side::Fields(side, 0));
                let telescopes = |check: &mut Self| check.telescope_of(fields);
                self.fields_row(equality.former, telescopes, 0, count, sides)
                    .map(Some)
            }
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                // Two closed numbers, and two integers of a fixed type
                // written out, are equal or not at once: nothing is
                // taken apart a `.Successor` at a time.
                let closed = match self.known_name(node.global()) {
                    Some(Known::Natural) => {
                        let left = self.natural_form(equality.left)?;
                        let right = self.natural_form(equality.right)?;
                        (left.rest.is_none() && right.rest.is_none())
                            .then(|| left.closed == right.closed)
                    }
                    Some(Known::FixedInteger { .. }) => {
                        let word = |check: &mut Self, side| -> Answer<_> {
                            Ok(match check.weak_head(side)? {
                                Value::Literal(literal) => {
                                    match check.state.region.literals[literal.0] {
                                        LiteralNode::Word {
                                            negative,
                                            magnitude,
                                            ..
                                        } => Some((
                                            negative,
                                            check.state.region.words(magnitude).to_vec(),
                                        )),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            })
                        };
                        match (word(self, equality.left)?, word(self, equality.right)?) {
                            (Some(left), Some(right)) => Some(left == right),
                            // Any other two are equal where their
                            // numbers are.
                            _ => return self.row_of_numbers(equality, of),
                        }
                    }
                    // Two float literals are one where their bits are.
                    Some(Known::Former {
                        table: Some(luminus_terms::Table::Float),
                        ..
                    }) => self.same_float(equality.left, equality.right)?,
                    _ => None,
                };
                match closed {
                    Some(true) => Ok(Some(Row::Type(known(self, unit)?))),
                    Some(false) => Ok(Some(Row::Type(known(self, empty)?))),
                    None => match self.row_of_view(equality, of)? {
                        Some(row) => Ok(Some(row)),
                        None => self.row_at_type(equality, node, &known, empty),
                    },
                }
            }
            _ => Ok(None),
        }
    }

    /// Whether two function types or two tuple types of one head are
    /// apart by the marks of their binders (`Check::marks_apart`); none
    /// where a class is not known, and no for any other two types.
    fn binders_apart(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Answer<Option<bool>> {
        let (mut left, mut right) = match (self.weak_head(left)?, self.weak_head(right)?) {
            (Value::FunctionType(left), Value::FunctionType(right))
            | (Value::TupleType(left), Value::TupleType(right)) => {
                (self.telescope_of(left)?, self.telescope_of(right)?)
            }
            _ => return Ok(Some(false)),
        };
        let mut answer = Some(false);
        while left.given() < left.count() && right.given() < right.count() {
            let marks = (
                self.next_binder(&left)?.mark,
                self.next_binder(&right)?.mark,
            );
            let (one, other) = (self.parameter(&left)?, self.parameter(&right)?);
            match self.marks_apart((marks.0, one), (marks.1, other))? {
                Some(true) => return Ok(Some(true)),
                Some(false) => {}
                None => answer = None,
            }
            let (one, other) = (self.state.region.local(one), self.state.region.local(other));
            self.give(&mut left, one)?;
            self.give(&mut right, other)?;
        }
        Ok(answer)
    }

    /// The row of the equality of two types of one head: for each binder
    /// of two function types and for their results, for each field of two
    /// tuple types, for each field of each constructor of one `type` at
    /// two runs of arguments, the equality of the two types. None for
    /// two applications of a declared former, and where a class of two
    /// function types is not known yet.
    fn row_of_one_shape(
        &mut self,
        equality: Equality<R::Unknown>,
    ) -> Answer<Option<Row<R::Unknown>>> {
        let (left, right) = (
            self.weak_head(equality.left)?,
            self.weak_head(equality.right)?,
        );
        // Each part: the constructor whose fields it is of, and how many
        // binders stand before it.
        let mut parts: Vec<(Option<u32>, u32)> = Vec::new();
        match (left, right) {
            (Value::FunctionType(closure), Value::FunctionType(_)) => {
                let count = self.telescope_of(closure)?.count();
                parts.extend((0..=count).map(|upto| (None, upto)));
            }
            (Value::TupleType(closure), Value::TupleType(_)) => {
                let count = self.telescope_of(closure)?.count();
                parts.extend((0..count).map(|upto| (None, upto)));
            }
            (Value::Rigid(rigid), Value::Rigid(_)) => {
                let node = self.state.region.rigids[rigid.0];
                if !matches!(
                    self.state
                        .declaration(&self.work, node.global(), Part::Kind),
                    Some(Declaration::Former { .. })
                ) {
                    return Ok(None);
                }
                let constructors = self.state.constructor_mentions(&self.work, node.mention);
                for (number, constructor) in (0..).zip(constructors) {
                    let Some(fields) = self.fields_of(node, constructor)?.0 else {
                        continue;
                    };
                    let count = fields.count() - fields.given();
                    parts.extend((0..count).map(|upto| (Some(number), upto)));
                }
            }
            _ => return Ok(None),
        }
        let types = self.state.region.reserve(parts.len());
        for (position, (constructor, upto)) in parts.iter().enumerate() {
            let node = RowNode::Over {
                former: equality.former,
                sort: equality.of,
                left,
                right,
                constructor: *constructor,
                upto: *upto,
            };
            let over = crate::rules::value::Over(self.state.region.rows.push(node));
            // With no binder before it, the part is the equality itself.
            let type_ = if *upto == 0 {
                let telescope = self.over_telescope(over)?;
                self.result(&telescope)?
            } else {
                Value::Over(over)
            };
            self.state.region.give(types.start + position as u32, type_);
        }
        let (block, tuple) = fields_with_no_name(parts.len());
        let instance = self.state.reading_of(block)?;
        let Value::TupleType(closure) =
            self.state
                .evaluate(&self.work, instance, *tuple, Environment::EMPTY)?
        else {
            return Err(Wrong::Malformed);
        };
        let telescope = self.telescope_of(closure)?;
        let row = RowNode::Fields {
            types,
            parameters: 0,
        };
        Ok(Some(Row::Fields(
            self.telescope_with_row(telescope, row),
            0,
        )))
    }

    /// The row of an equality at a `type`, by how its two sides are
    /// written.
    fn row_at_type(
        &mut self,
        equality: Equality<R::Unknown>,
        type_: RigidNode,
        known: &KnownValue<'_, 's, R>,
        empty: luminus_terms::Target,
    ) -> Answer<Option<Row<R::Unknown>>> {
        let Some(Declaration::Former { parameters, .. }) =
            self.state
                .declaration(&self.work, type_.global(), Part::Kind)
        else {
            return Ok(None);
        };
        let written = |check: &mut Self, side| -> Answer<Option<(u32, Arguments)>> {
            let side = check.weak_head(side)?;
            Ok(check
                .state
                .constructor_of(&check.work, side)?
                .map(|(node, number)| (number, node.arguments.unwrap_or(Arguments::NONE))))
        };
        let (left, right) = (
            written(self, equality.left)?,
            written(self, equality.right)?,
        );
        let constructors = self.state.constructor_mentions(&self.work, type_.mention);
        // Two classes of a quotient are equal where their values are
        // equivalent; a class is no record, so nothing else is read of
        // one.
        if let Some(Known::Quotient { equivalent }) = self.known_name(type_.global()) {
            let (Some((_, left)), Some((_, right))) = (left, right) else {
                return Ok(None);
            };
            let equivalent = self.companion(type_.global(), equivalent)?;
            let given = type_.arguments.unwrap_or(Arguments::NONE);
            let value = |check: &Self, arguments: Arguments, position| {
                check
                    .state
                    .region
                    .value(arguments.start + position)
                    .ok_or(Wrong::Malformed)
            };
            let arguments = [
                value(self, given, 0)?,
                value(self, given, 1)?,
                value(self, given, 2)?,
                value(self, left, parameters)?,
                value(self, right, parameters)?,
            ];
            let arguments = self.values(&arguments);
            let mention = self
                .state
                .unsited(equivalent, equality.former.mention.reading())?;
            return Ok(Some(Row::Type(self.state.region.rigid(RigidNode {
                mention,
                arguments: Some(arguments),
            }))));
        }
        let constructor = match (left, right) {
            (Some((left, _)), Some((right, _))) => {
                if left != right {
                    return Ok(Some(Row::Type(known(self, empty)?)));
                }
                *constructors.get(left as usize).ok_or(Wrong::Malformed)?
            }
            (one, other) => {
                let [only] = constructors[..] else {
                    return Ok(None);
                };
                // Neither side written: the row of a type that reaches
                // itself would open for ever.
                if one.is_none() && other.is_none() && self.reaches_itself(type_.global())? {
                    return Ok(None);
                }
                only
            }
        };
        let side = |written: Option<(u32, Arguments)>, value| match written {
            Some((_, arguments)) => Side::Written(arguments, parameters),
            None => Side::Fields(value, 0),
        };
        let sides = [side(left, equality.left), side(right, equality.right)];
        let Some(count) = self.fields_of(type_, constructor)?.0.map(|all| all.count()) else {
            // A constructor with no field: the two sides are one.
            let Some(Known::Equal { unit, .. }) = self.known_name(equality.former.global()) else {
                return Err(Wrong::Malformed);
            };
            return Ok(Some(Row::Type(known(self, unit)?)));
        };
        let telescopes = |check: &mut Self| {
            check
                .fields_of(type_, constructor)?
                .0
                .ok_or(Wrong::Malformed)
        };
        self.fields_row(equality.former, telescopes, parameters, count, sides)
            .map(Some)
    }

    /// The row of the fields of a tuple type or of a constructor: for
    /// each field, the `Equal`, at the type the field has under the
    /// fields of the right side, of the field of the left side cast there
    /// and of the field of the right side. `telescopes` gives the binders
    /// of the fields anew, the first `parameters` given.
    fn fields_row(
        &mut self,
        former: RigidNode,
        telescopes: impl Fn(&mut Self) -> Answer<Telescope>,
        parameters: u32,
        count: u32,
        sides: [Side<R::Unknown>; 2],
    ) -> Answer<Row<R::Unknown>> {
        let (mut left, mut right) = (telescopes(self)?, telescopes(self)?);
        let fields = count - parameters;
        let types = self.state.region.reserve(fields as usize);
        for field in 0..fields {
            let (before, after) = (self.parameter(&left)?, self.parameter(&right)?);
            let one = self.field_of_side(sides[0], field)?;
            let other = self.field_of_side(sides[1], field)?;
            // A cast between two types that are one is its value
            // (`cast.rs`), so a field whose type reads no field before it
            // is not cast: the rows of a value many constructors deep then
            // hold no cast inside a cast at each.
            let seen = if self.one_shape_as_written(before, after)? {
                one
            } else {
                self.cast_value(before, after, one)
            };
            let equal = self.equal_at(former, after, seen, other);
            self.state.region.give(types.start + field, equal);
            self.give(&mut left, one)?;
            self.give(&mut right, other)?;
        }
        let telescope = telescopes(self)?;
        let row = RowNode::Fields { types, parameters };
        Ok(Row::Fields(
            self.telescope_with_row(telescope, row),
            parameters,
        ))
    }

    fn field_of_side(&mut self, side: Side<R::Unknown>, field: u32) -> Answer<Value<R::Unknown>> {
        match side {
            Side::Written(arguments, skipped) => self
                .state
                .region
                .value(arguments.start + skipped + field)
                .ok_or(Wrong::Malformed),
            Side::Fields(value, skipped) => self.state.project(&self.work, value, skipped + field),
        }
    }

    /// Whether a type is known to be a proposition; a value that is no
    /// type is none.
    pub fn is_proposition(&mut self, type_: Value<R::Unknown>) -> Answer<bool> {
        match self.class_of(type_) {
            Ok(class) => Ok(class.proposition),
            Err(Refusal::Stuck(_) | Refusal::Wrong(Wrong::NotAType)) => Ok(false),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    /// The head of a type, for two types of two heads: none for a type
    /// that waits, a sort, and a proposition.
    fn type_head(&mut self, type_: Value<R::Unknown>) -> Answer<Option<TypeHead>> {
        let type_ = self.weak_head(type_)?;
        if self.is_proposition(type_)? {
            return Ok(None);
        }
        Ok(match type_ {
            Value::FunctionType(closure) => {
                let node = self.state.region.closures[closure.0];
                let (_, count, _) = self.state.shape(&self.work, node)?;
                // Where the kind is not found yet the equality stays as
                // written.
                match self.kind_read(node) {
                    Ok(kind) => Some(TypeHead::Function(kind, count)),
                    Err(Refusal::Stuck(_)) => None,
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
                }
            }
            Value::TupleType(closure) => {
                let node = self.state.region.closures[closure.0];
                Some(TypeHead::Tuple(self.state.shape(&self.work, node)?.1))
            }
            Value::Rigid(rigid) => {
                let global = self.state.region.rigids[rigid.0].global();
                let block = self
                    .state
                    .block_of(global)
                    .map_or(0, |block| Arc::as_ptr(block) as usize);
                Some(TypeHead::Former(block, global.member))
            }
            _ => None,
        })
    }

    /// The row of two integers of a fixed type: the equality of their
    /// numbers, `natural` of each where the type is unsigned and
    /// `integer` of each where it is signed or its sign is not known
    /// (`language/theory.md`, Conversion and equality). The member that
    /// reads the number is one the block in work states it reads
    /// (`Check::stated_mention`), stated so of this former, where its
    /// block was admitted with that shape (`known.rs`). None where the
    /// block states none.
    fn row_of_numbers(
        &mut self,
        equality: Equality<R::Unknown>,
        of: Value<R::Unknown>,
    ) -> Answer<Option<Row<R::Unknown>>> {
        let Value::Rigid(rigid) = of else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        let Some(fixed) = self.state.block_of(node.global()) else {
            return Ok(None);
        };
        let signed = match self.numeric(of) {
            Ok(crate::rules::numbers::Numeric::Fixed {
                signed: Some(false),
                ..
            }) => false,
            Ok(_) | Err(Refusal::Stuck(_)) => true,
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
        };
        let stating = if signed {
            Stating::IntegerOf
        } else {
            Stating::NaturalOf
        };
        let Some((read, reads)) =
            self.stated_mention(stating, Some((fixed, node.global().member)))?
        else {
            return Ok(None);
        };
        let to = match self.known_name(read) {
            Some(Known::NumberOf { of, .. }) => of,
            _ => return Err(Wrong::NoRule),
        };
        let to = self.companion(read, to)?;
        let to = self.known_value(to, equality.former.mention.reading())?;
        // `natural(width, x)` and `integer(sign, width, x)`: the
        // arguments of the type, the sign aside where it is unsigned.
        let given = node.arguments.ok_or(Wrong::Malformed)?;
        let mut keys = Vec::with_capacity(3);
        for position in u32::from(!signed)..given.count {
            let key = self.state.region.value(given.start + position);
            keys.push(key.ok_or(Wrong::Malformed)?);
        }
        let mut number = |check: &mut Self, side| {
            keys.push(side);
            let arguments = check.values(&keys);
            keys.pop();
            check.state.applied(&check.work, reads, arguments)
        };
        let (left, right) = (number(self, equality.left)?, number(self, equality.right)?);
        Ok(Some(Row::Type(self.equal_at(
            equality.former,
            to,
            left,
            right,
        ))))
    }

    /// The row of two values of any other declared former with a view:
    /// the equality of their numbers, `Equal(N, number(a), number(b))`
    /// (`language/theory.md`, Conversion and equality). The instance of
    /// `View` is the one the block in work states it read of the former
    /// (`Stating::View`), checked to be so when its block was admitted
    /// (`Known::ViewOf`), and applied to the arguments of the former. A
    /// `type` keeps its row by its constructors, which with injectivity
    /// says the same: a row read off the table would change with where the
    /// instance stands. None for a `type`, where the block states no
    /// instance, and where the number system waits, as on a sign not
    /// known.
    fn row_of_view(
        &mut self,
        equality: Equality<R::Unknown>,
        of: Value<R::Unknown>,
    ) -> Answer<Option<Row<R::Unknown>>> {
        let Value::Rigid(rigid) = of else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        if !matches!(
            self.state
                .declaration(&self.work, node.global(), Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(None);
        }
        let Some(block) = self.state.block_of(node.global()) else {
            return Ok(None);
        };
        let Some((read, instance)) =
            self.stated_mention(Stating::View, Some((block, node.global().member)))?
        else {
            return Ok(None);
        };
        if !matches!(self.known_name(read), Some(Known::ViewOf { .. })) {
            return Err(Wrong::NoRule);
        }
        let given = node
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        // The instance at the arguments of the former, and its type,
        // `View(T, N)`.
        let mention = match instance {
            Value::Rigid(rigid) => self.state.region.rigids[rigid.0].mention,
            Value::Neutral(neutral) => match self.state.region.neutrals[neutral.0].head {
                Head::Member(rigid) => self.state.region.rigids[rigid.0].mention,
                Head::Definition(mention) => mention,
                _ => return Err(Wrong::Malformed),
            },
            _ => return Err(Wrong::Malformed),
        };
        let mut type_ = self.state.declared_type(&self.work, mention)?;
        let view = if given.count() > 0 {
            let Value::FunctionType(closure) = self.weak_head(type_)? else {
                return Err(Wrong::Malformed);
            };
            let mut telescope = self.telescope_of(closure)?;
            for position in 0..given.count() {
                let argument = self.argument_at(given, position)?;
                self.give(&mut telescope, argument)?;
            }
            type_ = self.result(&telescope)?;
            self.state.applied(&self.work, instance, given)?
        } else {
            instance
        };
        let Value::Rigid(trait_) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let Some(arguments) = self.state.region.rigids[trait_.0].arguments else {
            return Ok(None);
        };
        let system = self.argument_at(arguments, 1)?;
        if !matches!(
            self.numeric(system),
            Ok(crate::rules::numbers::Numeric::Natural | crate::rules::numbers::Numeric::Integer)
        ) {
            return Ok(None);
        }
        let number = self.state.project(&self.work, view, 0)?;
        let of_side = |check: &mut Self, side| {
            let arguments = check.values(&[side]);
            check.state.applied(&check.work, number, arguments)
        };
        let (left, right) = (
            of_side(self, equality.left)?,
            of_side(self, equality.right)?,
        );
        Ok(Some(Row::Type(self.equal_at(
            equality.former,
            system,
            left,
            right,
        ))))
    }

    /// `(to: function (p: left) -> right, back: function (q: right) ->
    /// left)`.
    fn both_ways(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Answer<Value<R::Unknown>> {
        let (block, function) = both_ways();
        let instance = self.state.reading_of(block)?;
        let function = self
            .state
            .evaluate(&self.work, instance, *function, Environment::EMPTY)?;
        let given = self.values(&[left, right]);
        self.state.applied(&self.work, function, given)
    }

    /// Whether a `type` reaches itself through the types of its fields.
    /// O(the types its fields mention, each once).
    fn reaches_itself(&mut self, former: Global) -> Answer<bool> {
        let mut seen: Vec<Global> = Vec::new();
        let mut work = vec![former];
        while let Some(at) = work.pop() {
            self.state.step()?;
            for constructor in self.state.constructor_globals(&self.work, at) {
                let declared = self.state.type_by_rule(&self.work, constructor)?;
                let mut met = Vec::new();
                self.mentioned_globals(declared, &mut met)?;
                for global in met {
                    if !matches!(
                        self.state.declaration(&self.work, global, Part::Kind),
                        Some(Declaration::Former { .. })
                    ) {
                        continue;
                    }
                    // The result of a constructor mentions its own type.
                    if self.state.same_global(global, at)
                        && !self.field_mentions(constructor, at)?
                    {
                        continue;
                    }
                    if self.state.same_global(global, former) {
                        return Ok(true);
                    }
                    if !seen
                        .iter()
                        .any(|other| self.state.same_global(*other, global))
                    {
                        seen.push(global);
                        work.push(global);
                    }
                }
            }
        }
        Ok(false)
    }

    /// Whether the type of a field of a constructor mentions a member.
    fn field_mentions(&mut self, constructor: Global, sought: Global) -> Answer<bool> {
        let declared = self.state.type_by_rule(&self.work, constructor)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            let mut met = Vec::new();
            self.mentioned_globals(type_, &mut met)?;
            if met
                .iter()
                .any(|global| self.state.same_global(*global, sought))
            {
                return Ok(true);
            }
            self.bind(&mut telescope)?;
        }
        Ok(false)
    }

    /// Two telescopes that have as many binders left: the types of the
    /// binders are one, each under the same new variable, and so are the
    /// results where `results` says they have one.
    pub(crate) fn telescopes_one<A: Difference<R::Unknown>>(
        &mut self,
        mut left: Telescope,
        mut right: Telescope,
        results: bool,
        compare: &mut Compare<'_, 's, R, A>,
    ) -> Answer<Conversion<R::Unknown, A>> {
        if left.count() - left.given() != right.count() - right.given() {
            return Ok(self.different());
        }
        let mut answer = Conversion::Equal;
        if results {
            let (left, right) = (self.telescope_kind(&left), self.telescope_kind(&right));
            answer = self.kinds_one(left, right)?;
            if answer.ends() {
                return Ok(answer);
            }
        }
        while left.given() < left.count() {
            let marks = (
                self.next_binder(&left)?.mark,
                self.next_binder(&right)?.mark,
            );
            let (one, other) = (self.parameter(&left)?, self.parameter(&right)?);
            let next = compare(self, one, other)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let held = self.marks_one(marks.0, marks.1, one);
            let next = self.answer_of(held)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let variable = self.state.region.local(one);
            self.give(&mut left, variable)?;
            self.give(&mut right, variable)?;
        }
        if results {
            let (one, other) = (self.result(&left)?, self.result(&right)?);
            let next = compare(self, one, other)?;
            answer = self.and(answer, next);
        }
        Ok(answer)
    }

    /// A function type or a tuple type as the row it would be.
    pub(crate) fn row_of_binders(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Answer<Option<Row<R::Unknown>>> {
        Ok(match self.weak_head(type_)? {
            Value::FunctionType(closure) => Some(Row::Pointwise(self.telescope_of(closure)?)),
            Value::TupleType(closure) => Some(Row::Fields(self.telescope_of(closure)?, 0)),
            _ => None,
        })
    }

    /// Whether a type is a fact (`language/tokens.md`, Facts): a declared
    /// `external` former of class `ghost` applied, stated of values (a
    /// binder of the former is no type, `language/syntax.md`, A
    /// proposition left out), which no constructor builds and the search
    /// finds by its arguments. A former that takes no value, as `Name`, is
    /// data. O(the binders of the former) past its weak head and its
    /// class.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn is_fact(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        let type_ = self.weak_head(type_)?;
        let Value::Rigid(rigid) = type_ else {
            return Ok(false);
        };
        let former = self.state.region.rigids[rigid.0];
        if !matches!(
            self.state
                .declaration(&self.work, former.global(), Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(false);
        }
        if self.class_of(type_)? != crate::rules::class::TypeClass::GHOST {
            return Ok(false);
        }
        let declared = self.state.declared_type(&self.work, former.mention)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            let binder = self.parameter(&telescope)?;
            if !matches!(self.weak_head(binder)?, Value::Sort(..)) {
                return Ok(true);
            }
            self.bind(&mut telescope)?;
        }
        Ok(false)
    }

    /// Whether a value of a type left out of a call is looked for among
    /// the hypotheses in scope (`language/syntax.md`, What is left out, A
    /// proposition left out): the type is known to be a proposition, or it
    /// is of class `ghost` and stated of values. A declared former of
    /// class `ghost` applied is a fact; a `type` is stated of values where
    /// it has a parameter or index that is no type, or no constructor. A
    /// type that takes no value, as `List(T)`, is data and is not looked
    /// for. A function type to one of these is a fact of function type,
    /// which the elaborator keeps by the head of its result.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn found_in_scope(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        let type_ = self.weak_head(type_)?;
        let class = self.class_of(type_)?;
        if class.proposition {
            return Ok(true);
        }
        if class != crate::rules::class::TypeClass::GHOST {
            return Ok(false);
        }
        match type_ {
            Value::Rigid(rigid) => {
                let former = self.state.region.rigids[rigid.0];
                match self
                    .state
                    .declaration(&self.work, former.global(), Part::Kind)
                {
                    Some(Declaration::External { .. }) => Ok(true),
                    Some(Declaration::Former { .. }) => Ok(self.stated_of_values(former)?),
                    _ => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    /// Whether a `type` is stated of values: it has no constructor, or a
    /// binder of its former that is no type. O(its binders).
    fn stated_of_values(&mut self, former: RigidNode) -> Result<bool, Wrong> {
        if self
            .state
            .constructor_mentions(&self.work, former.mention)
            .is_empty()
        {
            return Ok(true);
        }
        let type_ = self.state.declared_type(&self.work, former.mention)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            let binder = self.parameter(&telescope)?;
            if !matches!(self.weak_head(binder)?, Value::Sort(..)) {
                return Ok(true);
            }
            self.bind(&mut telescope)?;
        }
        Ok(false)
    }

    /// The type of the two sides of an equality and the two sides, where
    /// a type is an `Equal`; none for any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn equal_sides(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Rule<'s, Option<[Value<R::Unknown>; 3]>, R> {
        Ok(self
            .equality(type_)?
            .map(|equality| [equality.of, equality.left, equality.right]))
    }

    /// The fields of a proof of an equality that stands for a tuple of
    /// proofs: a telescope whose binders not given yet are those fields.
    /// None for any other type. A tuple is checked against it as against
    /// a tuple type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn proof_fields(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Option<Telescope>, R> {
        if self.equality(type_)?.is_none() {
            return Ok(None);
        }
        Ok(self.record(type_)?.and_then(|record| record.telescope))
    }

    /// A type as an `Equal` at all its arguments; none for any other.
    /// O(1) beside bringing the type to its head.
    pub(crate) fn equality(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Answer<Option<Equality<R::Unknown>>> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        Ok(self.equality_of(self.state.region.rigids[rigid.0]))
    }

    /// A former at its arguments as an `Equal`.
    pub(crate) fn equality_of(&self, node: RigidNode) -> Option<Equality<R::Unknown>> {
        let arguments = node.arguments.filter(|given| given.count == 3)?;
        if !self.is_known(node.global(), |known| matches!(known, Known::Equal { .. })) {
            return None;
        }
        let value = |position| self.state.region.value(arguments.start + position);
        Some(Equality {
            former: RigidNode {
                arguments: None,
                ..node
            },
            of: value(0)?,
            left: value(1)?,
            right: value(2)?,
        })
    }

    /// `Equal(of, left, right)`, of the former another equality is of.
    pub(crate) fn equal_at(
        &mut self,
        former: RigidNode,
        of: Value<R::Unknown>,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Value<R::Unknown> {
        let arguments = self.values(&[of, left, right]);
        self.state.region.rigid(RigidNode {
            arguments: Some(arguments),
            ..former
        })
    }

    /// A run of values of the region.
    pub(crate) fn values(&mut self, values: &[Value<R::Unknown>]) -> Arguments {
        let run = self.state.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.state.region.give(run.start + position as u32, *value);
        }
        run
    }

    /// The rule of a `cast`: `from` and `to` are types, the proof is of
    /// an `Equal` of the two, and the value is of `from`. The cast is of
    /// `to`. The three first stand where nothing is counted, and the
    /// value where the cast stands: a cast compiles to its value. Its
    /// first step asks `from` (`Cast`, `parts.rs`).
    ///
    /// The levels of the equality add no fact: the proof is read for its
    /// two sides, in either order, at whatever sort it states them.
    pub fn cast(&mut self, node: Over<'s, R>) -> PartStep<'s, R, Cast<'s, R>> {
        self.enter_type();
        PartStep::asks(Box::new(Cast::From { node }), PartAt::Any)
    }

    /// Refuses unless a type is an `Equal` of two given sides, in either
    /// order, levels aside.
    fn proves_equal(
        &mut self,
        proved: Value<R::Unknown>,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        if let Some(unknown) = self.waits_on(proved)? {
            return Err(Refusal::Stuck(unknown));
        }
        let Some(equality) = self.equality(proved)? else {
            return Err(Wrong::Mismatch.into());
        };
        // Equality is symmetric and the proof is never read, so the two
        // sides are taken in either order.
        let mut first = None;
        for (one, other) in [(left, right), (right, left)] {
            let mut answer = Conversion::Equal;
            for (stated, side) in [(equality.left, one), (equality.right, other)] {
                let next = self.levels_aside(|check| check.conversion(stated, side))?;
                answer = self.and(answer, next);
            }
            match answer {
                Conversion::Equal => return Ok(()),
                Conversion::Blocked(blocked) => first = first.or(self.first_waits_on(blocked)),
                Conversion::Apart(_) => {}
            }
        }
        match first {
            Some(unknown) => Err(Refusal::Stuck(unknown)),
            None => Err(Wrong::Mismatch.into()),
        }
    }

    /// Says that a part a driver walked as a subject is a proof that the
    /// rule of a `cast` reads: a proof of an equality has one
    /// constructor, so it is taken apart with nothing to look at, and is
    /// no use of an erased value (rule 5 of Rules).
    pub fn subject_is_proof(
        &mut self,
        subject: &crate::rules::count::Subject,
        type_: Value<R::Unknown>,
    ) {
        self.take_subject(
            subject,
            crate::rules::count::SubjectKind::Taken {
                type_,
                constructors: 1,
                environment: None,
            },
        );
    }

    /// The rule of an `ap`: `family` is a function of one binder to a
    /// sort, `left` and `right` are of the type of that binder, and the
    /// proof is of the `Equal` of the two. The `ap` proves the `Equal`,
    /// at that sort, of the family at the one and at the other. Every
    /// part stands where nothing is counted. It states no level of its
    /// own: its type is made here and not typed. Its first step asks the
    /// family (`Ap`, `parts.rs`).
    pub fn ap(&mut self, node: Over<'s, R>) -> PartStep<'s, R, Ap<'s, R>> {
        self.enter_erased();
        PartStep::asks(Box::new(Ap::Family { node }), PartAt::Any)
    }
}

/// Which part the rule of a `cast` asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CastPart {
    /// The type it casts from, where nothing is counted.
    From,
    /// The type it casts to, where nothing is counted.
    To,
    /// The proof that the two are equal, where nothing is counted.
    Proof,
    /// The value, at the type it casts from, where the cast stands.
    Value,
}

/// The rule of a `cast` in work, each step with the parts given before
/// it.
pub enum Cast<'s, R: Run<'s>> {
    From {
        node: Over<'s, R>,
    },
    To {
        node: Over<'s, R>,
        from: Typed<R::Unknown>,
    },
    Proof {
        node: Over<'s, R>,
        from: Typed<R::Unknown>,
        to: Typed<R::Unknown>,
    },
    Value {
        node: Over<'s, R>,
        parts: [Typed<R::Unknown>; 3],
        to_type: Value<R::Unknown>,
    },
}

impl<'s, R: Run<'s>> crate::rules::undecided::sealed::Sealed for Cast<'s, R> {}

impl<'s, R: Run<'s>> Parts<'s, R> for Cast<'s, R> {
    type Part = CastPart;

    fn asked(&self) -> CastPart {
        match self {
            Self::From { .. } => CastPart::From,
            Self::To { .. } => CastPart::To,
            Self::Proof { .. } => CastPart::Proof,
            Self::Value { .. } => CastPart::Value,
        }
    }

    /// # Errors
    ///
    /// `NotAType`, `Misplaced`, `Mismatch` where the proof is of another
    /// equality, and the unknown a type waits on.
    fn taken(
        self: Box<Self>,
        check: &mut Check<'s, R>,
        part: Typed<R::Unknown>,
    ) -> Rule<'s, PartStep<'s, R, Self>, R> {
        match *self {
            Self::From { node } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                let next = Self::To { node, from: part };
                Ok(PartStep::asks(Box::new(next), PartAt::Any))
            }
            Self::To { node, from } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                let next = Self::Proof {
                    node,
                    from,
                    to: part,
                };
                Ok(PartStep::asks(Box::new(next), PartAt::Any))
            }
            Self::Proof { node, from, to } => {
                check.take(&part)?;
                let sides = (check.value(&from)?, check.value(&to)?);
                check.proves_equal(part.type_(), sides.0, sides.1)?;
                check.leave();
                let asked = check.expected(sides.0);
                let next = Self::Value {
                    node,
                    parts: [from, to, part],
                    to_type: sides.1,
                };
                Ok(PartStep::asks(Box::new(next), PartAt::Type(asked)))
            }
            Self::Value {
                node,
                parts,
                to_type,
            } => {
                check.take(&part)?;
                let [from, to, proof] = parts.each_ref().map(|part| check.here(part));
                let value = check.here(&part);
                Ok(PartStep::Typed(check.typed(
                    node,
                    to_type,
                    None,
                    |builder| builder.cast(from, to, proof, value),
                )))
            }
        }
    }
}

/// Which part the rule of an `ap` asks; each stands where nothing is
/// counted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ApPart {
    /// The family, a function of one binder to a sort.
    Family,
    /// The one side, at the type of the binder.
    Left,
    /// The other side, at the type of the binder.
    Right,
    /// The proof that the two sides are equal.
    Proof,
}

/// The rule of an `ap` in work, each step with the parts given before
/// it and what the rule read of them.
pub enum Ap<'s, R: Run<'s>> {
    Family {
        node: Over<'s, R>,
    },
    Left {
        node: Over<'s, R>,
        family: Typed<R::Unknown>,
        telescope: Telescope,
    },
    Right {
        node: Over<'s, R>,
        family: Typed<R::Unknown>,
        telescope: Telescope,
        left: Typed<R::Unknown>,
    },
    Proof {
        node: Over<'s, R>,
        parts: [Typed<R::Unknown>; 3],
        sides: [Value<R::Unknown>; 2],
        sort: Value<R::Unknown>,
    },
}

impl<'s, R: Run<'s>> crate::rules::undecided::sealed::Sealed for Ap<'s, R> {}

impl<'s, R: Run<'s>> Parts<'s, R> for Ap<'s, R> {
    type Part = ApPart;

    fn asked(&self) -> ApPart {
        match self {
            Self::Family { .. } => ApPart::Family,
            Self::Left { .. } => ApPart::Left,
            Self::Right { .. } => ApPart::Right,
            Self::Proof { .. } => ApPart::Proof,
        }
    }

    /// # Errors
    ///
    /// `NotAFunction`, `ArgumentCount`, `NotAType`, `Misplaced`,
    /// `Mismatch`, and the unknown a type waits on.
    fn taken(
        self: Box<Self>,
        check: &mut Check<'s, R>,
        part: Typed<R::Unknown>,
    ) -> Rule<'s, PartStep<'s, R, Self>, R> {
        match *self {
            Self::Family { node } => {
                check.take(&part)?;
                let telescope = check.telescope(part.type_())?;
                if telescope.count() != 1 {
                    return Err(Wrong::ArgumentCount.into());
                }
                let binder = check.parameter(&telescope)?;
                let asked = check.expected(binder);
                let next = Self::Left {
                    node,
                    family: part,
                    telescope,
                };
                Ok(PartStep::asks(Box::new(next), PartAt::Type(asked)))
            }
            Self::Left {
                node,
                family,
                telescope,
            } => {
                check.take(&part)?;
                let binder = check.parameter(&telescope)?;
                let asked = check.expected(binder);
                let next = Self::Right {
                    node,
                    family,
                    telescope,
                    left: part,
                };
                Ok(PartStep::asks(Box::new(next), PartAt::Type(asked)))
            }
            Self::Right {
                node,
                family,
                mut telescope,
                left,
            } => {
                check.take(&part)?;
                let (one, other) = (check.value(&left)?, check.value(&part)?);
                check.give(&mut telescope, one)?;
                let sort = check.result(&telescope)?;
                check.is_sort(sort)?;
                let next = Self::Proof {
                    node,
                    parts: [family, left, part],
                    sides: [one, other],
                    sort,
                };
                Ok(PartStep::asks(Box::new(next), PartAt::Any))
            }
            Self::Proof {
                node,
                parts,
                sides: [one, other],
                sort,
            } => {
                check.take(&part)?;
                check.proves_equal(part.type_(), one, other)?;
                let Some(equality) = check.equality(part.type_())? else {
                    return Err(Wrong::Mismatch.into());
                };
                let applied = check.value(&parts[0])?;
                let mut at = |value| {
                    let given = check.values(&[value]);
                    check.state.applied(&check.work, applied, given)
                };
                let (at_one, at_other) = (at(one)?, at(other)?);
                let type_ = check.equal_at(equality.former, sort, at_one, at_other);
                check.leave();
                let [family, left, right] = parts.each_ref().map(|part| check.here(part));
                let proof = check.here(&part);
                Ok(PartStep::Typed(check.typed(node, type_, None, |builder| {
                    builder.ap(family, left, right, proof)
                })))
            }
        }
    }
}
