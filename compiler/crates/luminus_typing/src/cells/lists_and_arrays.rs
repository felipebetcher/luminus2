//! **Lists and arrays.** The rules of a list written with its values
//! (`list`), of an array where code runs (`array`) and of a list of cells
//! seen as an array (`sized`, `language/memory.md`, Arrays).
//!
//! Each is a rule of parts (`parts.rs`), which asks each item.
//!
//! Time: O(the values) for a list or an array, in a loop.

use crate::kernel::layer::Typing;
use crate::kernel::steps::parts::{PartAt, PartStep, Parts};
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::typed::{Expected, Typed};
use crate::value::Value;
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::KnownForRules;
use luminus_conversion::rules_only::NumberLayersForRules;
use luminus_conversion::rules_only::TelescopeForRules;
use luminus_count::layer::{HoldsCountKept, HoldsCounting};
use luminus_count::log::{Given, Obligation};
use luminus_count::rules_only::LogForRules;
use luminus_terms::{Class, Form, Known, Primitive, Read, Term, WrittenPrimitive};
use luminus_work::builder::Fresh;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Typing<'_, 's> {
    /// The rule of a list: its type is the `List` at a type, and each of
    /// its `count` values has that type, standing where the first field
    /// of the constructor that prepends holds it, each a part asked in
    /// turn (`Items`). O(the values), in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no `List`, and the unknown it
    /// waits on.
    pub fn list(&mut self, node: Fresh, expected: Expected, count: usize) -> Rule<PartStep<Items>> {
        let type_ = self.asked_at(expected)?;
        let settled = self.converting().settled_head(type_)?;
        let head = settled.value();
        let Some(rigid) = settled.rigid() else {
            return Err(Wrong::ListUnexpected.into());
        };
        let rigid = self.machine.region()[rigid];
        let (Some(Known::List), Some(parameters)) = (
            self.converting().known_name(rigid.global()),
            rigid.arguments(),
        ) else {
            return Err(Wrong::ListUnexpected.into());
        };
        let prepend = self
            .machine
            .constructor_mention(
                self.writer,
                rigid.mention(),
                luminus_values::enumerations::ListForm::Prepend.number(),
            )
            .ok_or(Wrong::malformed())?;
        let declared = self.machine.declared_type(self.writer, prepend)?;
        let mut telescope = self.converting().telescope(declared)?;
        let of = self
            .machine
            .region()
            .argument(parameters, 0)
            .ok_or(Wrong::malformed())?;
        self.converting().give(&mut telescope, of)?;
        let mark = self.converting().next_binder(&telescope)?.mark;
        let item = self.converting().parameter(&telescope)?;
        let rule = Items {
            node,
            ends: ItemsEnd::List { type_, head },
            item,
            mark,
            count,
            items: Vec::with_capacity(count),
            raised: None,
        };
        Box::new(rule).next_item(self)
    }

    /// The rule of an array where code runs (`language/memory.md`,
    /// Arrays), of `count` items: its type is `Array(T, n)`, `n` that
    /// count; the type of its cells, `cells`, is the `List` of
    /// `Content(T)` the array fits; each item is a `T`, held as a field of
    /// the array is, each a part asked in turn (`Items`). O(the items),
    /// in a loop.
    ///
    /// # Errors
    ///
    /// `ListUnexpected` where the type is no array, `Mismatch` where the
    /// count or the cells differ, and the unknown it waits on.
    pub fn array(
        &mut self,
        node: Fresh,
        expected: Expected,
        cells: Value,
        count: usize,
    ) -> Rule<PartStep<Items>> {
        let (head, held) = self.array_head(expected, cells, Some(count))?;
        let rule = Items {
            node,
            ends: ItemsEnd::Array { head, cells },
            item: held,
            mark: None,
            count,
            items: Vec::with_capacity(count),
            raised: None,
        };
        Box::new(rule).next_item(self)
    }

    /// The rule of an array of one item repeated (`[e; n]`): its type is
    /// `Array(T, n)` at any count, a key among them, and its cells as
    /// those of an array of items; it asks the one item, a `T` at class
    /// `free`, since it is taken `n` times (`RepeatedItem`). O(1).
    ///
    /// # Errors
    ///
    /// As `array`, but for the count.
    pub fn repeated_array(
        &mut self,
        node: Fresh,
        expected: Expected,
        cells: Value,
    ) -> Rule<PartStep<RepeatedItem>> {
        let (head, held) = self.array_head(expected, cells, None)?;
        self.counting()
            .enter_held(held, Some(Class::Free), Given::built())?;
        self.count_kept_mut().given_starts(true);
        let raised = self.counting().raised();
        let asked = self.expected(held);
        let rule = RepeatedItem {
            node,
            head,
            cells,
            raised,
        };
        Ok(PartStep::asks(self, Box::new(rule), PartAt::Type(asked)))
    }

    /// What the rule of an array reads of the type asked: its weak head,
    /// an `Array(T, n)` whose cells `cells` fits, and `T`; where a count is
    /// given, `n` is that count.
    fn array_head(
        &mut self,
        expected: Expected,
        cells: Value,
        count: Option<usize>,
    ) -> Rule<(Value, Value)> {
        let type_ = self.asked_at(expected)?;
        let head = self.converting().settled_head(type_)?.value();
        let Some((
            Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            },
            arguments,
        )) = self.converting().known_applied(head)?
        else {
            return Err(Wrong::ListUnexpected.into());
        };
        let [held, length] = arguments[..] else {
            return Err(Wrong::malformed().into());
        };
        let closed = self.converting().natural_form(length)?;
        if let Some(count) = count {
            let stated_count = luminus_structures::natural::from_word(count as u64);
            if closed.rest().is_some() || *closed.closed() != stated_count {
                return Err(Wrong::Mismatch.into());
            }
        }
        self.fits_alone(head, cells)?;
        Ok((head, held))
    }

    /// The rule of a list of cells seen as an array (`language/memory.md`,
    /// The length of a content): it asks the array type, `Array(T, n)`;
    /// the mention of a member stated `array_length`; the list, where the
    /// array stands, whose type the array type fits; and the proof of its
    /// length, at the type the statement gives at `T`, `n` and the list,
    /// where nothing is counted (`Sized`). The value is the list's. O(1)
    /// beside the parts.
    pub fn sized(&mut self, node: Fresh) -> PartStep<Sized> {
        self.count_kept_mut().enter_type();
        PartStep::asks(self, Box::new(Sized::Type { node }), PartAt::Any)
    }
}

/// What the rule of a list or of an array ends with, beside its items.
enum ItemsEnd {
    /// A list: its type, and its weak head.
    List { type_: Value, head: Value },
    /// An array: its type at its weak head, and the type of its cells.
    Array { head: Value, cells: Value },
}

/// The rule of an array of one item repeated in work
/// (`Check::repeated_array`): it asks the item, and the array is written
/// where the item is taken.
pub struct RepeatedItem {
    node: Fresh,
    head: Value,
    cells: Value,
    /// Where the count stood before the item asked.
    raised: luminus_count::log::Raised,
}

impl crate::kernel::steps::waiting::sealed::Sealed for RepeatedItem {}

impl Parts for RepeatedItem {
    /// The position of the item, the one.
    type Part = usize;
    type Read = ();

    fn asked(&self) -> usize {
        0
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `Misplaced`, what the class of the item refuses, `Mismatch` where
    /// the type states no count, and where the type or the cells stated
    /// are not those.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        let Self {
            node,
            head,
            cells,
            raised,
        } = *self;
        check.take(&part)?;
        check.argument_ends(raised)?;
        let sort = Value::sort(None);
        let type_term = array_type_stated(check, node, head, sort)?;
        // The item is taken as many times as the count of the type says,
        // which evaluation reads off the term: a list where it is a closed
        // number, and a value nothing opens otherwise.
        if !matches!(check.writer.form(type_term).application(), Some((_, arguments)) if arguments.iter().nth(1).is_some())
        {
            return Err(Wrong::Mismatch.into());
        }
        let cells_term = array_cells_stated(check, node, cells, sort)?;
        let item = check.here(&part);
        let primitive = WrittenPrimitive::RepeatedArray {
            cells_type: cells_term,
            item,
        };
        Ok(PartStep::Typed(check.typed(node, head, None, |builder| {
            builder.primitive(type_term, primitive).term()
        })))
    }
}

/// The type an array is written at, the one a finished term states
/// (`Check::stated`), at its weak head `head`.
fn array_type_stated(
    check: &mut Typing<'_, '_>,
    node: Fresh,
    head: Value,
    sort: Value,
) -> Rule<Term> {
    check.stated(node, head, sort, |form| match form {
        Form::Primitive {
            type_,
            primitive: Primitive::Array { .. } | Primitive::RepeatedArray { .. },
        } => Some(type_),
        Form::Variable(_)
        | Form::Mention(..)
        | Form::Sort(..)
        | Form::FunctionType { .. }
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
        | Form::Match(..)
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Decided { .. }
        | Form::Ap { .. }
        | Form::Number { .. }
        | Form::Offset { .. }
        | Form::List { .. }
        | Form::Unknown { .. } => None,
    })
}

/// The type of the cells an array is written with, the one a finished
/// term states (`Check::stated`).
fn array_cells_stated(
    check: &mut Typing<'_, '_>,
    node: Fresh,
    cells: Value,
    sort: Value,
) -> Rule<Term> {
    check.stated(node, cells, sort, |form| match form {
        Form::Primitive {
            primitive:
                Primitive::Array { cells_type, .. } | Primitive::RepeatedArray { cells_type, .. },
            ..
        } => Some(cells_type),
        Form::Variable(_)
        | Form::Mention(..)
        | Form::Sort(..)
        | Form::FunctionType { .. }
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
        | Form::Match(..)
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Decided { .. }
        | Form::Ap { .. }
        | Form::Number { .. }
        | Form::Offset { .. }
        | Form::List { .. }
        | Form::Unknown { .. } => None,
    })
}

/// The rule of a list or of an array in work: it asks each item in
/// turn, at the type of an item, held as a field of the value built.
pub struct Items {
    node: Fresh,
    ends: ItemsEnd,
    item: Value,
    mark: Option<Class>,
    count: usize,
    items: Vec<Typed>,
    /// Where the count stood before the item asked.
    raised: Option<luminus_count::log::Raised>,
}

impl crate::kernel::steps::waiting::sealed::Sealed for Items {}

impl Parts for Items {
    /// The position of the item asked.
    type Part = usize;
    type Read = ();

    fn asked(&self) -> usize {
        self.items.len()
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `Misplaced`, and what the class of the item refuses.
    fn taken<'s>(
        mut self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        check.take(&part)?;
        let raised = self.raised.take().ok_or(Wrong::malformed())?;
        check.argument_ends(raised)?;
        if matches!(self.ends, ItemsEnd::List { .. }) && self.mark == Some(Class::Linear) {
            check
                .counting()
                .oblige(Obligation::InProgram { type_: self.item })?;
        }
        self.items.push(part);
        self.next_item(check)
    }
}

impl<'s> Items {
    /// Asks the next item where it stands, or ends the list or the array
    /// once each is taken.
    fn next_item(mut self: Box<Self>, check: &mut Typing<'_, 's>) -> Rule<PartStep<Self>> {
        if self.items.len() < self.count {
            check
                .counting()
                .enter_held(self.item, self.mark, Given::built())?;
            check.count_kept_mut().given_starts(true);
            self.raised = Some(check.counting().raised());
            let asked = check.expected(self.item);
            return Ok(PartStep::asks(check, self, PartAt::Type(asked)));
        }
        let Self {
            node, ends, items, ..
        } = *self;
        let sort = Value::sort(None);
        let typed = match ends {
            ItemsEnd::List { type_, head } => {
                let stated =
                    check.stated(node, head, sort, |form| form.list().map(|(type_, _)| type_))?;
                let items: Vec<Term> = items.iter().map(|part| check.here(part)).collect();
                check.typed(node, type_, None, |builder| {
                    builder.list(stated, &items).term()
                })
            }
            ItemsEnd::Array { head, cells } => {
                let type_term = array_type_stated(check, node, head, sort)?;
                let cells_term = array_cells_stated(check, node, cells, sort)?;
                let items: Vec<Term> = items.iter().map(|part| check.here(part)).collect();
                let primitive = WrittenPrimitive::Array {
                    cells_type: cells_term,
                    items: &items,
                };
                check.typed(node, head, None, |builder| {
                    builder.primitive(type_term, primitive).term()
                })
            }
        };
        Ok(PartStep::Typed(typed))
    }
}

/// Which part the rule of a list of cells seen as an array asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SizedPart {
    /// The array type, where nothing is counted.
    Type,
    /// The member stated `array_length`, where nothing is counted.
    Statement,
    /// The list of cells, where the array stands.
    Cells,
    /// The proof of its length, where nothing is counted.
    Length,
}

/// The rule of a list of cells seen as an array in work.
pub enum Sized {
    Type {
        node: Fresh,
    },
    Statement {
        node: Fresh,
        type_: Typed,
    },
    Cells {
        node: Fresh,
        type_: Typed,
        statement: Typed,
        array: Value,
        arguments: [Value; 2],
    },
    Length {
        node: Fresh,
        parts: [Typed; 3],
        array: Value,
    },
}

impl crate::kernel::steps::waiting::sealed::Sealed for Sized {}

impl Parts for Sized {
    type Part = SizedPart;
    type Read = ();

    fn asked(&self) -> SizedPart {
        match self {
            Self::Type { .. } => SizedPart::Type,
            Self::Statement { .. } => SizedPart::Statement,
            Self::Cells { .. } => SizedPart::Cells,
            Self::Length { .. } => SizedPart::Length,
        }
    }

    fn reads<'s>(&self, _check: &mut Typing<'_, 's>, _part: &Typed) -> Rule<()> {
        Ok(())
    }

    /// # Errors
    ///
    /// `NotAType`, `KnownShape` where the statement is no `array_length`,
    /// `Mismatch` where the type stated is no array, and the unknown a
    /// type waits on.
    fn taken<'s>(
        self: Box<Self>,
        check: &mut Typing<'_, 's>,
        part: Typed,
        (): (),
    ) -> Rule<PartStep<Self>> {
        match *self {
            Self::Type { node } => {
                check.take(&part)?;
                check.is_sort(part.type_())?;
                let next = Self::Statement { node, type_: part };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Any))
            }
            Self::Statement { node, type_ } => {
                check.take(&part)?;
                check.count_kept_mut().leave();
                let array = check.value(&type_)?;
                let Some((
                    Known::Former {
                        table: Some(luminus_terms::Table::Array),
                        ..
                    },
                    arguments,
                )) = check.converting().known_applied(array)?
                else {
                    return Err(Wrong::Mismatch.into());
                };
                let [held, count] = arguments[..] else {
                    return Err(Wrong::malformed().into());
                };
                let known = check.value(&part)?;
                let Some(rigid) = check
                    .converting()
                    .settled_head(known)?
                    .member_applied(check.machine.region())
                else {
                    return Err(Wrong::KnownShape.into());
                };
                if rigid.arguments().is_some()
                    || check.converting().known_name(rigid.global()) != Some(Known::ArrayLength)
                {
                    return Err(Wrong::KnownShape.into());
                }
                let next = Self::Cells {
                    node,
                    type_,
                    statement: part,
                    array,
                    arguments: [held, count],
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Fits(array)))
            }
            Self::Cells {
                node,
                type_,
                statement,
                array,
                arguments: [held, count],
            } => {
                check.take(&part)?;
                let list = check.value(&part)?;
                let mut telescope = check.converting().telescope(statement.type_())?;
                for given in [held, count, list] {
                    check.converting().give(&mut telescope, given)?;
                }
                let proved = check.converting().result(&telescope)?;
                check.count_kept_mut().enter_erased();
                let asked = check.expected(proved);
                let next = Self::Length {
                    node,
                    parts: [type_, part, statement],
                    array,
                };
                Ok(PartStep::asks(check, Box::new(next), PartAt::Type(asked)))
            }
            Self::Length { node, parts, array } => {
                // Taken where it was asked, where nothing is counted.
                check.take(&part)?;
                check.count_kept_mut().leave();
                let [type_, cells, statement] = parts;
                let type_ = check.here(&type_);
                let cells = check.here_inferred(&cells)?;
                let statement = check.here_inferred(&statement)?;
                let proof = check.here(&part);
                let primitive = WrittenPrimitive::Sized {
                    cells,
                    proof,
                    statement,
                };
                Ok(PartStep::Typed(check.typed(node, array, None, |builder| {
                    builder.primitive(type_, primitive).term()
                })))
            }
        }
    }
}
