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
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Readings::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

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
//! | a sort, one `type` at two runs of arguments | a tuple: for each constructor, for each field the equality of the two types, then, with an index, of the two equations of the index; for a quotient, then, of the two equalities of classes |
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
//! the binders cast (`RowNode::Over`, `ValueForm::Over`). No term writes
//! that type, so it is a value of its own, which the telescope reads as
//! a function type. This is how CIC^obs compares two dependent products
//! (Pujet and Tabareau, POPL 2022, figure 4) and two applications of
//! one inductive type, by the types of the fields of each constructor
//! and never by the parameters (Pujet, Leray and Tabareau, TOPLAS 2025,
//! section 5.1). A `type` stands at the level of its fields, so a former
//! made injective in a parameter through a field stands above that
//! parameter. Its indices are read as CIC^obs reads them through
//! Fordism (section 5.2): each a parameter, and each constructor a field
//! more, the equation of the indices it gives with those of the type, so
//! the row holds under all the fields the equality of the two equations
//! (`Part::Index`). The equation of several indices is the `Equal` of
//! two tuples at the tuple type of the indices (`RowNode::Binders`),
//! whose row is that of any tuple: each equation under those before
//! it. A quotient's classes are one by its relation, which no field
//! holds: its row holds, over two values, the equality of
//! their two equalities of classes (`Part::Related`), as CC^obs compares
//! two quotient types. Each part is one `RowNode::Over`, a type over the
//! binders it is under, which `row_part_binders` gives and
//! `part_past_its_binders` reads past. The parts are a telescope
//! (`RowNode::Shape`): each binder of the second type is cast along its
//! own part, called on the binders before it, so a part is read over
//! the parts before it, and the cast says its proof.
//!
//! A `type` that holds itself gives a row that holds the equality it is
//! the row of. Rows are opened one level at a time, and conversion
//! answers that two equalities it is already comparing are one where it
//! meets them again inside their own rows (`machine.rs`): the rows are
//! unfoldings, so two equalities are one where no finite depth tells
//! them apart.
//!
//! Time: O(the binders or the fields of the head of `T`) for each
//! opening; a part of two types of one shape is made where it is read,
//! O(the parts up to it). Space: one type for each field. What bounds it: a row holds
//! equalities at the types of the parts of `T`, or of the fields of a
//! side that is written.

use crate::layer::Gives;
use crate::rules_only::CastForRules;
use crate::rules_only::ConstructorsForRules;
use crate::rules_only::KindsForRules;
use crate::rules_only::KnownForRules;
use crate::rules_only::MentionsForRules;
use crate::rules_only::NumberLayersForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::rules_only::ValuesOfForRules;
use luminus_values::value::ValueForm;
use std::sync::{Arc, Mutex, OnceLock};

use luminus_terms::{
    Binder, Block, ConstructorNumber, Declaration, Default, Kind, Known, Read, Stating, Term,
    TermBuilder,
};

use crate::comparison::undecided::Conversion;
use crate::comparison::values_of::{ByConstructors, ValuesOf};
use crate::layer::Aside;
use crate::layer::Converting;
use crate::types::telescope::{Telescope, TupleType};
use crate::value::{Arguments, AsItStands, Environment, Global, Part, RigidNode, RowNode, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};

type Answer<T> = Result<T, Wrong>;

/// A side of an equality at a record, read by its fields.
#[derive(Clone, Copy, Debug)]
enum Side {
    /// Written with the constructor: its fields.
    Written(Arguments),
    /// Read by its fields.
    Fields(Value),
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
pub struct Equality {
    pub former: RigidNode,
    pub of: Value,
    pub left: Value,
    pub right: Value,
}

/// The value of a name the rules know, mentioned where an equality is.
type KnownValue<'a, 's> =
    dyn Fn(&mut Converting<'_, 's>, luminus_terms::Target) -> Answer<Value> + 'a;

/// What an `Equal` stands for.
#[derive(Debug)]
pub enum Row {
    /// A type of its own.
    Type(Value),
    /// Under the binders of a function type, an equality.
    Pointwise(Telescope),
    /// A tuple of equalities: its fields, after so many binders that are
    /// given.
    Fields(Telescope, u32),
}

/// A part of the equality of two types of one shape, and the parts
/// before it that its casts are along: `count` of them from `first`.
#[derive(Clone, Copy, Debug)]
struct ShapePart {
    part: Part,
    first: u32,
    count: u32,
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
                    type_: nothing.term(),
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
        let Some((_, body)) = block.declaration(member).and_then(Declaration::definition) else {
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
            let binder = binder(builder, name, from.term());
            let arrow = builder.function_type(Kind::Erased, &[(variable, binder)], to);
            binder_of(builder, field, arrow.term())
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
            (first, binder(&mut builder, "A", nothing.term())),
            (second, binder(&mut builder, "B", nothing.term())),
        ];
        let function = builder.function(Kind::Erased, &binders, both);
        let member = builder.reserve();
        builder.define(member, nothing, function);
        let block = builder
            .freeze()
            .expect("the block of the rows is closed and whole");
        let Some((_, body)) = block.declaration(member).and_then(Declaration::definition) else {
            unreachable!("the member was defined");
        };
        (Arc::new(block), body)
    })
}

impl<'s> Converting<'_, 's> {
    /// What a type that is an `Equal` stands for; none for any other
    /// type, and for an equality that stays as written.
    pub(super) fn row_of_type(&mut self, type_: Value) -> Answer<Option<Row>> {
        let read = self.weak_head(type_)?.as_it_stands();
        match self.equality_read(read) {
            Some(equality) => self.row(equality),
            None => Ok(None),
        }
    }

    fn row_by_head(&mut self, equality: Equality) -> Answer<Option<Row>> {
        let Some(Known::Equal { unit, empty }) = self.known_name(equality.former.global()) else {
            return Err(Wrong::malformed());
        };
        let known = |check: &mut Converting<'_, 's>, target| -> Answer<Value> {
            let global = check.companion(equality.former.global(), target)?;
            check.known_value(global, equality.former.mention().reading())
        };
        let of = self.weak_head(equality.of)?;
        if self.is_proposition(of)? {
            return Ok(Some(Row::Type(known(self, unit)?)));
        }
        match of.as_it_stands() {
            ValueForm::FunctionType(over) => {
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
            ValueForm::Sort(..) => {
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
            ValueForm::TupleType(_) | ValueForm::Over(_) => {
                let Some(tuple) = self.tuple_type_read(of.as_it_stands()) else {
                    return Ok(None);
                };
                let telescope = self.tuple_telescope(tuple)?;
                let (before, count) = (telescope.given(), telescope.count());
                let sides = [equality.left, equality.right].map(Side::Fields);
                let telescopes = |check: &mut Self| check.tuple_telescope(tuple);
                let by_constructors = ByConstructors::of_a_tuple();
                self.fields_row(
                    by_constructors,
                    equality.former,
                    telescopes,
                    before,
                    count,
                    sides,
                )
                .map(Some)
            }
            ValueForm::Rigid(rigid) => {
                let node = self.machine.region()[rigid];
                // Two closed numbers, and two integers of a fixed type
                // written out, are equal or not at once: nothing is
                // taken apart a `.Successor` at a time.
                let closed = match self.known_name(node.global()) {
                    Some(Known::Natural) => {
                        let left = self.natural_form(equality.left)?;
                        let right = self.natural_form(equality.right)?;
                        (left.rest().is_none() && right.rest().is_none())
                            .then(|| left.closed() == right.closed())
                    }
                    Some(Known::FixedInteger { .. }) => {
                        let word = |check: &mut Self, side| -> Answer<_> {
                            Ok(
                                if let Some(literal) =
                                    check.weak_head(side)?.as_it_stands().literal()
                                {
                                    check.machine.region()[literal].word().map(
                                        |(_, negative, magnitude)| {
                                            (
                                                negative,
                                                check.machine.region().words(magnitude).to_vec(),
                                            )
                                        },
                                    )
                                } else {
                                    None
                                },
                            )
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
            ValueForm::Function(_)
            | ValueForm::Constructed(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Literal(_) => Ok(None),
        }
    }

    /// Whether two function types or two tuple types of one head are
    /// apart by the marks of their binders (`Check::marks_apart`); none
    /// where a class is not known, and no for any other two types.
    fn binders_apart(&mut self, left: Value, right: Value) -> Answer<Option<bool>> {
        let (left, right) = (
            self.weak_head(left)?.as_it_stands(),
            self.weak_head(right)?.as_it_stands(),
        );
        let (mut left, mut right) = match (
            (left.function_type(), right.function_type()),
            (self.tuple_type_read(left), self.tuple_type_read(right)),
        ) {
            ((Some(left), Some(right)), _) => (self.telescope_of(left)?, self.telescope_of(right)?),
            (_, (Some(left), Some(right))) => {
                (self.tuple_telescope(left)?, self.tuple_telescope(right)?)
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
            let (one, other) = (
                self.machine.values().local(one),
                self.machine.values().local(other),
            );
            self.give(&mut left, one)?;
            self.give(&mut right, other)?;
        }
        Ok(answer)
    }

    /// The row of the equality of two types of one head: for each binder
    /// of two function types and for their results, for each field of two
    /// tuple types, the equality of the two types; for one `type` at two
    /// runs of arguments, what its constructors hold (`parts_of_one_former`).
    /// Each part is read over the parts before it (`shape_part`). None for
    /// two applications of a declared former, and where a class of two
    /// function types is not known yet.
    fn row_of_one_shape(&mut self, equality: Equality) -> Answer<Option<Row>> {
        let (left, right) = (
            self.weak_head(equality.left)?,
            self.weak_head(equality.right)?,
        );
        let Some(parts) = self.parts_of_one_shape(left, right, None)? else {
            return Ok(None);
        };
        let (block, tuple) = fields_with_no_name(parts.len());
        let instance = self.machine.reading_of(block)?;
        let Some(closure) = self
            .machine
            .evaluate(self.writer, instance, *tuple, Environment::EMPTY)?
            .as_it_stands_or_fault()?
            .tuple_type()
        else {
            return Err(Wrong::malformed());
        };
        let telescope = self.telescope_of(closure)?;
        let row = RowNode::Shape {
            former: equality.former,
            sort: equality.of,
            left,
            right,
        };
        Ok(Some(Row::Fields(
            self.telescope_with_row(telescope, row),
            0,
        )))
    }

    /// The type of the next part of the equality of two types of one
    /// shape, the parts before it `given` (`RowNode::Shape`): a row type
    /// over its binders, each binder cast along its own part called on
    /// the binders before it (`language/theory.md`, Equality: each part
    /// is under the binders before it, `function (x: A) -> Equal(B(x),
    /// B'(cast(A, A', _, x)))`). O(the parts up to it).
    pub(super) fn shape_part(&mut self, row: RowNode, given: Arguments) -> Answer<Value> {
        let Some((former, sort, left, right)) = row.shape() else {
            return Err(Wrong::malformed());
        };
        let position = given.count();
        let parts = self
            .parts_of_one_shape(left, right, Some(position))?
            .ok_or(Wrong::malformed())?;
        let next = *parts.get(position as usize).ok_or(Wrong::ArgumentCount)?;
        let proofs = given
            .skipping(next.first)
            .and_then(|run| run.first(next.count))
            .ok_or(Wrong::malformed())?;
        self.part_type(RowNode::Over {
            former,
            sort,
            left,
            right,
            part: next.part,
            proofs,
        })
    }

    /// The parts of the equality of two types of one shape, as far as
    /// the part `upto` where one is named: those of two function types or
    /// two tuple types, or of one `type` at two runs of arguments
    /// (`parts_of_one_former`). None for any other two types.
    fn parts_of_one_shape(
        &mut self,
        left: Value,
        right: Value,
        upto: Option<u32>,
    ) -> Answer<Option<Vec<ShapePart>>> {
        let binders = |count: u32| {
            let last = upto.map_or(count, |upto| upto.min(count));
            (0..=last)
                .map(|upto| ShapePart {
                    part: Part::Binder {
                        constructor: None,
                        upto,
                    },
                    first: 0,
                    count: upto,
                })
                .collect()
        };
        let (left, right) = (left.as_it_stands(), right.as_it_stands());
        let tuples = (self.tuple_type_read(left), self.tuple_type_read(right));
        Ok(Some(
            match ((left.function_type(), right.function_type()), tuples) {
                ((Some(closure), Some(_)), _) => binders(self.telescope_of(closure)?.count()),
                (_, (Some(tuple), Some(_))) => {
                    let telescope = self.tuple_telescope(tuple)?;
                    match (telescope.count() - telescope.given()).checked_sub(1) {
                        Some(last) => binders(last),
                        None => Vec::new(),
                    }
                }
                _ => {
                    let region = self.machine.region();
                    let (Some(node), Some(_)) =
                        (left.member_applied(region), right.member_applied(region))
                    else {
                        return Ok(None);
                    };
                    return self.parts_of_one_former(node, upto);
                }
            },
        ))
    }

    /// The parts of the equality of two applications of one `type`, its
    /// former read as CIC^obs reads an inductive type once Fordism has
    /// made its indices parameters (Pujet, Leray and Tabareau, TOPLAS
    /// 2025, sections 5.1 and 5.2): for each constructor, the equality of
    /// the type of each field under the fields before it, then, where the
    /// type has an index, of the equation of the indices the constructor
    /// holds; and where two values are one by a relation (`values_of.rs`),
    /// of the two relations, whose values are cast along the part of the
    /// one field of the class. As far as the part `upto` where one is
    /// named. None for a former that is no `type`.
    fn parts_of_one_former(
        &mut self,
        node: RigidNode,
        upto: Option<u32>,
    ) -> Answer<Option<Vec<ShapePart>>> {
        if !self
            .machine
            .declaration(self.writer, node.global())
            .and_then(Declaration::former)
            .is_some()
        {
            return Ok(None);
        }
        let parameters = self.machine.parameters(self.writer, node.global())?;
        let indexed = node
            .arguments()
            .is_some_and(|arguments| arguments.count() > parameters);
        let constructors = self
            .machine
            .constructor_mentions(self.writer, node.mention());
        let reached = |parts: &Vec<ShapePart>| upto.is_some_and(|upto| parts.len() as u32 > upto);
        let mut parts = Vec::new();
        let mut of_the_first = 0;
        for (number, constructor) in ConstructorNumber::each(constructors.len()).zip(constructors) {
            if reached(&parts) {
                return Ok(Some(parts));
            }
            let fields = self
                .fields_of(node, constructor)?
                .0
                .map_or(0, |fields| fields.count() - fields.given());
            if parts.is_empty() {
                of_the_first = fields;
            }
            let first = parts.len() as u32;
            parts.extend((0..fields).map(|upto| ShapePart {
                part: Part::Binder {
                    constructor: Some(number),
                    upto,
                },
                first,
                count: upto,
            }));
            if indexed {
                parts.push(ShapePart {
                    part: Part::Index {
                        constructor: number,
                    },
                    first,
                    count: fields,
                });
            }
        }
        if let ValuesOf::ByRelation(_) = self.values_of(node.global()) {
            parts.push(ShapePart {
                part: Part::Related,
                first: 0,
                count: of_the_first,
            });
        }
        Ok(Some(parts))
    }

    /// The type of a part of the equality of two types of one shape: a
    /// row type over its binders, or, where it has none, what it is past
    /// them.
    fn part_type(&mut self, node: RowNode) -> Answer<Value> {
        match self.row_part_binders(node)? {
            Some(telescope) if telescope.given() == telescope.count() => {
                let given = self.given(&telescope);
                self.part_past_its_binders(node, Some(given))
            }
            Some(_) => Ok(Value::over(self.machine.values().row(node))),
            None => self.part_past_its_binders(node, None),
        }
    }

    /// What a part of the equality of two types of one shape is once its
    /// binders are given, those of the first type in `given`, none for a
    /// part with no binder: the `Equal`, at the sort, of the types of the
    /// next binder of each type, or of their results, or of the two
    /// equations of an index, or of the two equalities of classes.
    pub(super) fn part_past_its_binders(
        &mut self,
        node: RowNode,
        given: Option<Arguments>,
    ) -> Answer<Value> {
        let Some((former, sort, left, right, part, proofs)) = node.over() else {
            return Err(Wrong::malformed());
        };
        match part {
            Part::Binder { constructor, .. } => {
                let (Some(mut one), Some(mut other)) = (
                    self.side_binders(left, constructor)?,
                    self.side_binders(right, constructor)?,
                ) else {
                    return Err(Wrong::malformed());
                };
                self.give_cast(&mut one, &mut other, given, proofs)?;
                let (of_one, of_other) = if one.given() < one.count() {
                    (self.parameter(&one)?, self.parameter(&other)?)
                } else {
                    (
                        self.nested(|check| check.result(&one))?,
                        self.nested(|check| check.result(&other))?,
                    )
                };
                self.equal_at(former, sort, of_one, of_other)
            }
            Part::Index { constructor } => {
                let (one, other) = match (
                    self.side_binders(left, Some(constructor))?,
                    self.side_binders(right, Some(constructor))?,
                ) {
                    (Some(mut one), Some(mut other)) => {
                        self.give_cast(&mut one, &mut other, given, proofs)?;
                        (
                            self.nested(|check| check.result(&one))?,
                            self.nested(|check| check.result(&other))?,
                        )
                    }
                    // A constructor with no binder is its result.
                    _ => (
                        self.constructor_declared(left, constructor)?,
                        self.constructor_declared(right, constructor)?,
                    ),
                };
                let one = self.index_equation(former, left, one)?;
                let other = self.index_equation(former, right, other)?;
                self.equal_at(former, sort, one, other)
            }
            Part::Related => {
                let given = given.ok_or(Wrong::malformed())?;
                let value = |check: &Self, position| {
                    check
                        .machine
                        .region()
                        .argument(given, position)
                        .ok_or(Wrong::malformed())
                };
                let (x, y) = (value(self, 3)?, value(self, 4)?);
                let one = self.classes_one(left, [x, y], None)?;
                // The values are cast along the part of the one field of
                // the class, which is the equality of the two types of
                // values.
                let along = self.machine.region().argument(proofs, 0);
                let along = along.ok_or(Wrong::malformed())?;
                let other = self.classes_one(right, [x, y], Some((left, along)))?;
                self.equal_at(former, sort, one, other)
            }
        }
    }

    /// The binders of one of the two types a part is over, anew: those of
    /// a function type or of a tuple type, or the fields of a constructor
    /// of a `type` applied, its parameters given. None for a constructor
    /// with no binder.
    fn side_binders(
        &mut self,
        type_: Value,
        constructor: Option<ConstructorNumber>,
    ) -> Answer<Option<Telescope>> {
        let head = self.weak_head(type_)?.as_it_stands();
        if constructor.is_none()
            && let Some(tuple) = self.tuple_type_read(head)
        {
            return Ok(Some(self.tuple_telescope(tuple)?));
        }
        match (head, constructor) {
            (ValueForm::FunctionType(closure), None) => Ok(Some(self.telescope_of(closure)?)),
            (ValueForm::Rigid(rigid), Some(number)) => {
                let node = self.machine.region()[rigid];
                let constructor = self
                    .machine
                    .constructor_mention(self.writer, node.mention(), number)
                    .ok_or(Wrong::malformed())?;
                Ok(self.fields_of(node, constructor)?.0)
            }
            _ => Err(Wrong::malformed()),
        }
    }

    /// The binders a part is over, none given past what the side gives
    /// (the parameters of a constructor): those of the first type up to
    /// the part, every field of a constructor for its index, and the
    /// binders of `Equivalent` past the three of the first quotient for
    /// its relation. None for a constructor with no binder.
    pub(super) fn row_part_binders(&mut self, node: RowNode) -> Answer<Option<Telescope>> {
        let Some((_, _, left, _, part, _)) = node.over() else {
            return Err(Wrong::malformed());
        };
        let telescope = match part {
            Part::Binder { constructor, upto } => {
                self.side_binders(left, constructor)?.map(|mut telescope| {
                    telescope.count = telescope.given() + upto;
                    telescope
                })
            }
            Part::Index { constructor } => self.side_binders(left, Some(constructor))?,
            Part::Related => {
                let Some(node) = self
                    .weak_head(left)?
                    .as_it_stands()
                    .member_applied(self.machine.region())
                else {
                    return Err(Wrong::malformed());
                };
                let ValuesOf::ByRelation(related) = self.values_of(node.global()) else {
                    return Err(Wrong::malformed());
                };
                let equivalent = self.companion(node.global(), related.equivalent)?;
                let mention = self.mentioned_here(equivalent, node.mention().reading())?;
                let declared = self.machine.declared_type(self.writer, mention)?;
                let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() else {
                    return Err(Wrong::malformed());
                };
                let mut telescope = self.telescope_of(closure)?;
                let given = node.arguments().ok_or(Wrong::malformed())?;
                for position in 0..3 {
                    let argument = self.argument_at(given, position)?;
                    self.give(&mut telescope, argument)?;
                }
                Some(telescope)
            }
        };
        Ok(telescope)
    }

    /// Gives the binders of the first type the values given, and those of
    /// the second the same values each cast to the type it has there,
    /// along its proof: the part of the binder in `proofs`, called on the
    /// binders before it.
    fn give_cast(
        &mut self,
        one: &mut Telescope,
        other: &mut Telescope,
        given: Option<Arguments>,
        proofs: Arguments,
    ) -> Answer<()> {
        let Some(values) = given else {
            return Ok(());
        };
        let start = one.given();
        for position in start..values.count() {
            let value = self.machine.region().argument(values, position);
            let value = value.ok_or(Wrong::malformed())?;
            let (before, after) = (self.parameter(one)?, self.parameter(other)?);
            let seen = if self.one_shape_as_written(before, after)? {
                value
            } else {
                let binder = position - start;
                let part = self.machine.region().argument(proofs, binder);
                let part = part.ok_or(Wrong::malformed())?;
                let proof = if binder == 0 {
                    part
                } else {
                    let before = values
                        .skipping(start)
                        .and_then(|run| run.first(binder))
                        .ok_or(Wrong::malformed())?;
                    self.machine.applied(self.writer, part, before)?
                };
                self.cast_along(before, after, value, proof)
            };
            self.give(one, value)?;
            self.give(other, seen)?;
        }
        Ok(())
    }

    /// The type a constructor with no binder gives, read at a side's
    /// former.
    fn constructor_declared(&mut self, type_: Value, number: ConstructorNumber) -> Answer<Value> {
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::malformed());
        };
        let constructor = self
            .machine
            .constructor_mention(self.writer, node.mention(), number)
            .ok_or(Wrong::malformed())?;
        Ok(self.machine.declared_type(self.writer, constructor)?)
    }

    /// The equation of the indices a constructor holds (Fordism, TOPLAS
    /// 2025, section 5.2): the equality of two tuples at the tuple type of
    /// the indices (`RowNode::Binders`), the indices of `type_` and those
    /// of `result`, the type the constructor gives. One index gives
    /// `Equal(X, x, y)`. Several give the `Equal` of the two tuples, whose
    /// row is the tuple of the equations, each under those before it: an
    /// index whose type reads an earlier one is cast along the equations
    /// before it, as a field of any tuple is (`fields_row`). O(the
    /// indices).
    fn index_equation(&mut self, former: RigidNode, type_: Value, result: Value) -> Answer<Value> {
        let (type_, result) = (self.weak_head(type_)?, self.weak_head(result)?);
        let region = self.machine.region();
        let (Some(of_type), Some(of_result)) = (
            type_.as_it_stands().member_applied(region),
            result.as_it_stands().member_applied(region),
        ) else {
            return Err(Wrong::malformed());
        };
        let parameters = self.machine.parameters(self.writer, of_type.global())?;
        let (Some(at), Some(given)) = (of_type.arguments(), of_result.arguments()) else {
            return Err(Wrong::malformed());
        };
        let (Some(of_one), Some(of_other)) = (at.skipping(parameters), given.skipping(parameters))
        else {
            return Err(Wrong::malformed());
        };
        if of_one.count() != of_other.count() {
            return Err(Wrong::malformed());
        }
        let indices = self.indices_of(type_)?;
        let indices = self.machine.values().row(indices);
        if of_one.count() == 1 {
            let telescope = self.tuple_telescope(TupleType::Binders(indices))?;
            let of = self.parameter(&telescope)?;
            let (x, y) = (self.argument_at(of_one, 0)?, self.argument_at(of_other, 0)?);
            return self.equal_at(former, of, x, y);
        }
        let indices = Value::over(indices);
        let one = self.machine.values().tuple(of_one);
        let other = self.machine.values().tuple(of_other);
        self.equal_at(former, indices, one, other)
    }

    /// The tuple type of the indices of an application of a `type`, at
    /// its parameters (`RowNode::Binders`): the binders of its former
    /// past its parameters. O(1).
    fn indices_of(&mut self, of: Value) -> Answer<RowNode> {
        let Some(node) = self
            .weak_head(of)?
            .as_it_stands_or_fault()?
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::malformed());
        };
        let parameters = self.machine.parameters(self.writer, node.global())?;
        let given = node.arguments().ok_or(Wrong::malformed())?;
        let (Some(before), Some(indices)) = (given.first(parameters), given.skipping(parameters))
        else {
            return Err(Wrong::malformed());
        };
        let declared = self.machine.declared_type(self.writer, node.mention())?;
        let Some(closure) = self
            .weak_head(declared)?
            .as_it_stands_or_fault()?
            .function_type()
        else {
            return Err(Wrong::malformed());
        };
        Ok(RowNode::Binders {
            closure,
            given: before,
            count: indices.count(),
        })
    }

    /// `Equivalent(T, Related, objective, x, y)` of a quotient type: the
    /// equality of the classes of `x` and `y`. Where `cast_from` is the
    /// other quotient, the two values are of its type, and are cast to
    /// this one's first, along the proof given beside it.
    fn classes_one(
        &mut self,
        quotient: Value,
        values: [Value; 2],
        cast_from: Option<(Value, Value)>,
    ) -> Answer<Value> {
        let Some(node) = self
            .weak_head(quotient)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::malformed());
        };
        let ValuesOf::ByRelation(related) = self.values_of(node.global()) else {
            return Err(Wrong::malformed());
        };
        let given = node.arguments().ok_or(Wrong::malformed())?;
        let of = self.argument_at(given, 0)?;
        let values = match cast_from {
            Some((from, proof)) => {
                let Some(from) = self
                    .weak_head(from)?
                    .as_it_stands()
                    .member_applied(self.machine.region())
                else {
                    return Err(Wrong::malformed());
                };
                let from = from.arguments().ok_or(Wrong::malformed())?;
                let from = self.argument_at(from, 0)?;
                if self.one_shape_as_written(from, of)? {
                    values
                } else {
                    values.map(|value| self.cast_along(from, of, value, proof))
                }
            }
            None => values,
        };
        let arguments = [
            of,
            self.argument_at(given, 1)?,
            self.argument_at(given, 2)?,
            values[0],
            values[1],
        ];
        let equivalent = self.companion(node.global(), related.equivalent)?;
        let arguments = self.values(&arguments);
        let mention = self.mentioned_here(equivalent, node.mention().reading())?;
        Ok(self
            .machine
            .member_at(self.writer, RigidNode::new(mention, Some(arguments)))?)
    }

    /// The row of an equality at a `type`, by how its two sides are
    /// written.
    fn row_at_type(
        &mut self,
        equality: Equality,
        type_: RigidNode,
        known: &KnownValue<'_, 's>,
        empty: luminus_terms::Target,
    ) -> Answer<Option<Row>> {
        let Some((_, parameters, _)) = self
            .machine
            .declaration(self.writer, type_.global())
            .and_then(Declaration::former)
        else {
            return Ok(None);
        };
        let written = |check: &mut Self, side| -> Answer<Option<(ConstructorNumber, Arguments)>> {
            let side = check.weak_head(side)?;
            Ok(check
                .machine
                .constructor_of(check.writer, side)?
                .map(|node| (node.number(), node.fields())))
        };
        let (left, right) = (
            written(self, equality.left)?,
            written(self, equality.right)?,
        );
        let constructors = self
            .machine
            .constructor_mentions(self.writer, type_.mention());
        // Two values are one by their constructors, or by a relation.
        let by_constructors = match self.values_of(type_.global()) {
            ValuesOf::ByConstructors(evidence) => evidence,
            ValuesOf::ByRelation(_) => {
                let (Some((_, left)), Some((_, right))) = (left, right) else {
                    return Ok(None);
                };
                let value = |check: &Self, fields: Arguments| {
                    check
                        .machine
                        .region()
                        .argument(fields, 0)
                        .ok_or(Wrong::malformed())
                };
                let values = [value(self, left)?, value(self, right)?];
                let of = self.machine.member_at(self.writer, type_)?;
                let row = self.classes_one(of, values, None)?;
                return Ok(Some(Row::Type(row)));
            }
        };
        let constructor = match (left, right) {
            (Some((left, _)), Some((right, _))) => {
                if left != right {
                    return Ok(Some(Row::Type(known(self, empty)?)));
                }
                *left.item(&constructors).ok_or(Wrong::malformed())?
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
        let side = |written: Option<(ConstructorNumber, Arguments)>, value| match written {
            Some((_, fields)) => Side::Written(fields),
            None => Side::Fields(value),
        };
        let sides = [side(left, equality.left), side(right, equality.right)];
        let Some(count) = self.fields_of(type_, constructor)?.0.map(|all| all.count()) else {
            // A constructor with no field: the two sides are one.
            let Some(Known::Equal { unit, .. }) = self.known_name(equality.former.global()) else {
                return Err(Wrong::malformed());
            };
            return Ok(Some(Row::Type(known(self, unit)?)));
        };
        let telescopes = |check: &mut Self| {
            check
                .fields_of(type_, constructor)?
                .0
                .ok_or(Wrong::malformed())
        };
        self.fields_row(
            by_constructors,
            equality.former,
            telescopes,
            parameters,
            count,
            sides,
        )
        .map(Some)
    }

    /// The row of the fields of a tuple type or of a constructor: for
    /// each field, the `Equal`, at the type the field has under the
    /// fields of the right side, of the field of the left side cast there
    /// and of the field of the right side. `telescopes` gives the binders
    /// of the fields anew, the first `parameters` given. Only values one
    /// by their constructors are so taken apart.
    fn fields_row(
        &mut self,
        _: ByConstructors,
        former: RigidNode,
        telescopes: impl Fn(&mut Self) -> Answer<Telescope>,
        parameters: u32,
        count: u32,
        sides: [Side; 2],
    ) -> Answer<Row> {
        let (mut left, mut right) = (telescopes(self)?, telescopes(self)?);
        let fields = count - parameters;
        let held = self.machine.values().reserve(4 * fields as usize);
        for field in 0..fields {
            let (before, after) = (self.parameter(&left)?, self.parameter(&right)?);
            let one = self.field_of_side(sides[0], field)?;
            let other = self.field_of_side(sides[1], field)?;
            // A cast between two types that are one is its value
            // (`cast.rs`), so a field whose type reads no field before it
            // is not cast: the rows of a value many constructors deep then
            // hold no cast inside a cast at each.
            let before = if self.one_shape_as_written(before, after)? {
                after
            } else {
                before
            };
            for (position, value) in [before, after, one, other].into_iter().enumerate() {
                let at = 4 * field + position as u32;
                self.machine.values().give(held, at, value);
            }
            self.give(&mut left, one)?;
            self.give(&mut right, other)?;
        }
        let telescope = telescopes(self)?;
        let row = RowNode::Sides {
            former,
            sides: held,
            parameters,
        };
        Ok(Row::Fields(
            self.telescope_with_row(telescope, row),
            parameters,
        ))
    }

    fn field_of_side(&mut self, side: Side, field: u32) -> Answer<Value> {
        match side {
            Side::Written(fields) => self
                .machine
                .region()
                .argument(fields, field)
                .ok_or(Wrong::malformed()),
            Side::Fields(value) => Ok(self.machine.project(self.writer, value, field)?),
        }
    }

    /// Whether a type is known to be a proposition; a value that is no
    /// type is none.
    pub fn is_proposition(&mut self, type_: Value) -> Answer<bool> {
        match self.class_of(type_) {
            Ok(class) => Ok(class.proposition),
            Err(Refusal::Stuck(_) | Refusal::Wrong(Wrong::NotAType)) => Ok(false),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    /// The head of a type, for two types of two heads: none for a type
    /// that waits, a sort, and a proposition.
    fn type_head(&mut self, type_: Value) -> Answer<Option<TypeHead>> {
        let type_ = self.weak_head(type_)?;
        if self.is_proposition(type_)? {
            return Ok(None);
        }
        Ok(match type_.as_it_stands() {
            ValueForm::FunctionType(closure) => {
                let node = self.machine.region()[closure];
                let (_, count, _) = self.machine.shape(self.writer, node)?;
                // Where the kind is not found yet the equality stays as
                // written.
                match self.kind_read(node) {
                    Ok(kind) => Some(TypeHead::Function(kind, count)),
                    Err(Refusal::Stuck(_)) => None,
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
                }
            }
            ValueForm::TupleType(_) | ValueForm::Over(_) => {
                match self.tuple_type_read(type_.as_it_stands()) {
                    Some(tuple) => {
                        let telescope = self.tuple_telescope(tuple)?;
                        Some(TypeHead::Tuple(
                            (telescope.count() - telescope.given()) as usize,
                        ))
                    }
                    None => None,
                }
            }
            ValueForm::Rigid(rigid) => {
                let global = self.machine.region()[rigid].global();
                let block = self
                    .machine
                    .block_of(global)
                    .map_or(0, |block| Arc::as_ptr(block) as usize);
                Some(TypeHead::Former(block, global.member()))
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::Function(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Literal(_) => None,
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
    fn row_of_numbers(&mut self, equality: Equality, of: Value) -> Answer<Option<Row>> {
        let Some(node) = of.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(None);
        };
        let Some(fixed) = self.machine.block_of(node.global()) else {
            return Ok(None);
        };
        let signed = match self.numeric(of) {
            Ok(crate::arithmetic::numbers::Numeric::Fixed {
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
            self.stated_mention(stating, Some((fixed, node.global().member())))?
        else {
            return Ok(None);
        };
        let to = match self.known_name(read) {
            Some(Known::NumberOf { of, .. }) => of,
            _ => return Err(Wrong::NoRule),
        };
        let to = self.companion(read, to)?;
        let to = self.known_value(to, equality.former.mention().reading())?;
        // `natural(width, x)` and `integer(sign, width, x)`: the
        // arguments of the type, the sign aside where it is unsigned.
        let given = node.arguments().ok_or(Wrong::malformed())?;
        let mut keys = Vec::with_capacity(3);
        for position in u32::from(!signed)..given.count() {
            let key = self.machine.region().argument(given, position);
            keys.push(key.ok_or(Wrong::malformed())?);
        }
        let mut number = |check: &mut Self, side| {
            keys.push(side);
            let arguments = check.values(&keys);
            keys.pop();
            check.machine.applied(check.writer, reads, arguments)
        };
        let (left, right) = (number(self, equality.left)?, number(self, equality.right)?);
        Ok(Some(Row::Type(self.equal_at(
            equality.former,
            to,
            left,
            right,
        )?)))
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
    fn row_of_view(&mut self, equality: Equality, of: Value) -> Answer<Option<Row>> {
        let Some(node) = of.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(None);
        };
        if !self
            .machine
            .declaration(self.writer, node.global())
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(None);
        }
        let Some(block) = self.machine.block_of(node.global()) else {
            return Ok(None);
        };
        let Some((read, instance)) =
            self.stated_mention(Stating::View, Some((block, node.global().member())))?
        else {
            return Ok(None);
        };
        if !matches!(self.known_name(read), Some(Known::ViewOf { .. })) {
            return Err(Wrong::NoRule);
        }
        let given = node.given();
        // The instance at the arguments of the former, and its type,
        // `View(T, N)`.
        let mention = match instance.as_it_stands() {
            ValueForm::Rigid(rigid) => self.machine.region()[rigid].mention(),
            ValueForm::Neutral(neutral) => {
                let head = self.machine.region()[neutral].head();
                match self.machine.region().member_called(head) {
                    Some(mention) => mention,
                    None => return Err(Wrong::malformed()),
                }
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return Err(Wrong::malformed()),
        };
        let mut type_ = self.machine.declared_type(self.writer, mention)?;
        let view = if given.count() > 0 {
            let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
                return Err(Wrong::malformed());
            };
            let mut telescope = self.telescope_of(closure)?;
            for position in 0..given.count() {
                let argument = self.argument_at(given, position)?;
                self.give(&mut telescope, argument)?;
            }
            type_ = self.result(&telescope)?;
            self.machine.applied(self.writer, instance, given)?
        } else {
            instance
        };
        let Some(trait_) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let Some(arguments) = trait_.arguments() else {
            return Ok(None);
        };
        let system = self.argument_at(arguments, 1)?;
        if !matches!(
            self.numeric(system),
            Ok(crate::arithmetic::numbers::Numeric::Natural
                | crate::arithmetic::numbers::Numeric::Integer)
        ) {
            return Ok(None);
        }
        let number = self.machine.project(self.writer, view, 0)?;
        let of_side = |check: &mut Self, side| {
            let arguments = check.values(&[side]);
            check.machine.applied(check.writer, number, arguments)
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
        )?)))
    }

    /// `(to: function (p: left) -> right, back: function (q: right) ->
    /// left)`.
    fn both_ways(&mut self, left: Value, right: Value) -> Answer<Value> {
        let (block, function) = both_ways();
        let instance = self.machine.reading_of(block)?;
        let function =
            self.machine
                .evaluate(self.writer, instance, *function, Environment::EMPTY)?;
        let given = self.values(&[left, right]);
        Ok(self.machine.applied(self.writer, function, given)?)
    }

    /// Whether a `type` reaches itself through the types of its fields.
    /// O(the types its fields mention, each once).
    fn reaches_itself(&mut self, former: Global) -> Answer<bool> {
        let mut seen: Vec<Global> = Vec::new();
        let mut work = vec![former];
        while let Some(at) = work.pop() {
            self.machine.step()?;
            for constructor in self.machine.constructor_globals(self.writer, at) {
                let declared = self.machine.type_by_rule(self.writer, constructor)?;
                let mut met = Vec::new();
                self.mentioned_globals(declared, &mut met)?;
                for global in met {
                    if !self
                        .machine
                        .declaration(self.writer, global)
                        .and_then(Declaration::former)
                        .is_some()
                    {
                        continue;
                    }
                    // The result of a constructor mentions its own type.
                    if self.machine.same_global(global, at)
                        && !self.field_mentions(constructor, at)?
                    {
                        continue;
                    }
                    if self.machine.same_global(global, former) {
                        return Ok(true);
                    }
                    if !seen
                        .iter()
                        .any(|other| self.machine.same_global(*other, global))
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
        let declared = self.machine.type_by_rule(self.writer, constructor)?;
        let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            let mut met = Vec::new();
            self.mentioned_globals(type_, &mut met)?;
            if met
                .iter()
                .any(|global| self.machine.same_global(*global, sought))
            {
                return Ok(true);
            }
            self.bind(&mut telescope)?;
        }
        Ok(false)
    }

    /// A function type or a tuple type as the row it would be.
    pub(crate) fn row_of_binders(&mut self, type_: Value) -> Answer<Option<Row>> {
        let type_ = self.weak_head(type_)?.as_it_stands();
        Ok(match type_ {
            ValueForm::FunctionType(closure) => Some(Row::Pointwise(self.telescope_of(closure)?)),
            ValueForm::TupleType(_) | ValueForm::Over(_) => match self.tuple_type_read(type_) {
                Some(tuple) => {
                    let telescope = self.tuple_telescope(tuple)?;
                    let before = telescope.given();
                    Some(Row::Fields(telescope, before))
                }
                None => None,
            },
            ValueForm::Sort(..)
            | ValueForm::Function(_)
            | ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Literal(_) => None,
        })
    }

    /// Whether a type is a fact (`language/tokens.md`, Facts): a declared
    /// `external` former of class `ghost` applied, stated of values (a
    /// binder of the former is no type, `language/syntax.md`, A
    /// proposition left out), which no constructor builds and the search
    /// finds by its arguments. A former that takes no value, as `Name`, is
    /// data. The answer reads the former's declaration alone, the class
    /// its sort states among the rest, never its arguments: an argument
    /// not known yet, as `T` of `Array(T, n)`, does not move it, so it
    /// waits on none (Lean's `isClass?` and Rocq's `is_class_type` read
    /// the head constant alone so too). O(the binders of the former)
    /// past its weak head.
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn is_fact(&mut self, type_: Value) -> Rule<bool> {
        // A question of the search for tokens, which proposes and whose
        // proposals the rules check: a type whose head is not known yet is
        // no fact to it, read as it stands. The stages ask again where its
        // statement ends (`luminus_checker_tokens`, `stages.rs`).
        let type_ = self.weak_head(type_)?;
        let Some(former) = type_.as_it_stands().member_applied(self.machine.region()) else {
            return Ok(false);
        };
        if !self
            .machine
            .declaration(self.writer, former.global())
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(false);
        }
        if self.stated_class(former)? != Some(luminus_terms::Class::Ghost) {
            return Ok(false);
        }
        let declared = self.machine.declared_type(self.writer, former.mention())?;
        let Some(closure) = self.settled_head(declared)?.function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        let stopped = self.over_binders(&mut telescope, |check, _, binder| {
            Ok::<_, Refusal>(match check.settled_head(binder)?.sort_parts().is_some() {
                true => Gives::Variable,
                false => Gives::Stops(()),
            })
        })?;
        Ok(stopped.is_some())
    }

    /// Whether a value of a type left out of a call is looked for among
    /// the hypotheses in scope (`language/syntax.md`, What is left out, A
    /// proposition left out): the type is known to be a proposition, or it
    /// is of class `ghost` and stated of values. A declared former of
    /// class `ghost` applied to a value is a fact, the one question
    /// `is_fact` asks: one that takes no value, as `Name`, is data and is
    /// not looked for, so its default comes in; a `type` is stated of values where
    /// it has a parameter or index that is no type, or no constructor. A
    /// type that takes no value, as `List(T)`, is data and is not looked
    /// for. A function type to one of these is a fact of function type,
    /// which the checker keeps by the head of its result.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn found_in_scope(&mut self, type_: Value) -> Rule<bool> {
        let settled = self.settled_head(type_)?;
        let type_ = settled.value();
        let class = self.class_of(type_)?;
        if class.proposition {
            return Ok(true);
        }
        if class != crate::types::class::TypeClass::GHOST {
            return Ok(false);
        }
        match settled.member_applied(self.machine.region()) {
            Some(former) => match self.machine.declaration(self.writer, former.global()) {
                Some(Declaration::External { .. }) => self.is_fact(type_),
                Some(Declaration::Former { .. }) => Ok(self.stated_of_values(former)?),
                _ => Ok(false),
            },
            None => Ok(false),
        }
    }

    /// Whether a `type` is stated of values: it has no constructor, or a
    /// binder of its former that is no type. O(its binders).
    fn stated_of_values(&mut self, former: RigidNode) -> Result<bool, Wrong> {
        if self
            .machine
            .constructor_mentions(self.writer, former.mention())
            .is_empty()
        {
            return Ok(true);
        }
        let type_ = self.machine.declared_type(self.writer, former.mention())?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        let stopped = self.over_binders(&mut telescope, |check, _, binder| {
            Ok::<_, Wrong>(
                match check
                    .weak_head(binder)?
                    .as_it_stands()
                    .sort_parts()
                    .is_some()
                {
                    true => Gives::Variable,
                    false => Gives::Stops(()),
                },
            )
        })?;
        Ok(stopped.is_some())
    }

    /// The type of the two sides of an equality and the two sides, where
    /// a type is an `Equal`; none for any other type.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn equal_sides(&mut self, type_: Value) -> Rule<Option<[Value; 3]>> {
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
    pub fn proof_fields(&mut self, type_: Value) -> Rule<Option<Telescope>> {
        let read = self.weak_head(type_)?.as_it_stands();
        if self.equality_read(read).is_none() {
            return Ok(None);
        }
        Ok(self.record(type_)?.and_then(|record| record.telescope))
    }

    /// A head read as an `Equal` at all its arguments: of a `Settled`
    /// head, or of a value read as it stands by a reader that says so.
    /// O(1).
    pub(crate) fn equality_read(&self, head: impl Into<AsItStands>) -> Option<Equality> {
        let rigid = head.into().member_applied(self.machine.region())?;
        self.equality_of(rigid)
    }

    /// A former at its arguments as an `Equal`.
    pub(crate) fn equality_of(&self, node: RigidNode) -> Option<Equality> {
        let arguments = node.arguments().filter(|given| given.count() == 3)?;
        if !self.is_known(node.global(), |known| matches!(known, Known::Equal { .. })) {
            return None;
        }
        let value = |position| self.machine.region().argument(arguments, position);
        Some(Equality {
            former: node.at(None),
            of: value(0)?,
            left: value(1)?,
            right: value(2)?,
        })
    }
}

/// What of `equality.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait EqualityForRules<'s> {
    /// What an `Equal` stands for, by the head of the type of its sides.
    fn row(&mut self, equality: Equality) -> Answer<Option<Row>>;
    /// A type as an `Equal` at all its arguments; none for any other.
    /// O(1) beside bringing the type to its head.
    ///
    /// # Errors
    ///
    /// The wait where the head of the type is not known yet, and the bound
    /// of the check.
    fn equality(&mut self, type_: Value) -> Rule<Option<Equality>>;
    /// `Equal(of, left, right)`, of the former another equality is of.
    ///
    /// # Errors
    ///
    /// `Malformed` where the former is no `type` of three binders.
    fn equal_at(
        &mut self,
        former: RigidNode,
        of: Value,
        left: Value,
        right: Value,
    ) -> Result<Value, Wrong>;
    /// A run of values of the region.
    fn values(&mut self, values: &[Value]) -> Arguments;
    /// Refuses unless a type is an `Equal` of two given sides, in either
    /// order, levels aside.
    fn proves_equal(&mut self, proved: Value, left: Value, right: Value) -> Rule<()>;
}

impl<'s> EqualityForRules<'s> for Converting<'_, 's> {
    fn row(&mut self, equality: Equality) -> Answer<Option<Row>> {
        self.nested(|check| check.row_by_head(equality))
    }

    fn equality(&mut self, type_: Value) -> Rule<Option<Equality>> {
        let settled = self.settled_head(type_)?;
        Ok(self.equality_read(settled))
    }

    fn equal_at(
        &mut self,
        former: RigidNode,
        of: Value,
        left: Value,
        right: Value,
    ) -> Result<Value, Wrong> {
        let arguments = self.values(&[of, left, right]);
        Ok(self
            .machine
            .member_at(self.writer, former.at(Some(arguments)))?)
    }

    fn values(&mut self, values: &[Value]) -> Arguments {
        let run = self.machine.values().reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.machine.values().give(run, position as u32, *value);
        }
        run
    }

    fn proves_equal(&mut self, proved: Value, left: Value, right: Value) -> Rule<()> {
        if let Some(unknown) = self.waits_on(proved)? {
            return Err(Refusal::Stuck(unknown));
        }
        let read = self.weak_head(proved)?.as_it_stands();
        let Some(equality) = self.equality_read(read) else {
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
                Conversion::Blocked(blocked) => first = first.or(self.kept.first_waits_on(blocked)),
                Conversion::Apart(_) => {}
            }
        }
        match first {
            Some(unknown) => Err(Refusal::Stuck(unknown)),
            None => Err(Wrong::Mismatch.into()),
        }
    }
}
