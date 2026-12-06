//! `layout(T)`: the layout of a type as data (`language/memory.md`,
//! Layout; `language/compilation.md`, Layout).
//!
//! **The rule.** `layout` is a declared function the block states
//! (`Known::Layout`), and a call of it at a type is read by these rules
//! where a rule that compares opens it (`equation.rs`, `called_value`),
//! as the equation of an external is. Its value is made of the
//! constructors of `Layout`. `size` and `align` are definitions of the
//! library over that value, so they compute with it, and are atoms of
//! decided arithmetic where it is stuck.
//!
//! - A type of class `ghost` or `tracked`, and a sort, is
//!   `.Record(.Erased(.End), 0, 1)`; a function type that runs is
//!   `.Scalar(.Code, 8, 8)`.
//! - A former of the backend's table (`Known::Former`, `Table`) is its
//!   row: a byte, an address, an array, `Unaligned`, a float, and a
//!   vector, the unsigned number of its bytes at the lesser of its size
//!   and 16, its count of lanes what the library's `count` computes. A
//!   fixed integer of closed sign and width is a number of its bytes. At the
//!   call itself, an array is `.Array(layout(T), n)` and `Unaligned(T)`
//!   is `.Unaligned(layout(T))`, whatever `T` and `n` are; inside a
//!   record the element is laid out, since its size gives the offsets.
//! - A tuple type and a `type` of one constructor are a record: each
//!   field with bytes at the next offset its alignment divides, the size
//!   rounded up to the largest alignment. A field is erased where it is
//!   held at `ghost` or `tracked`, or where its type is of such a class
//!   under the parameters of the `type` as they are declared.
//! - A `type` of several constructors is the record of the one built
//!   alone, where the others are never built (`built.rs`, at any depth);
//!   with two built, the records with no tag where the
//!   indices leave one constructor at each instance (`needs_tag`), the
//!   niche shape where every constructor but one takes no byte and that
//!   one's niche leaves out a value for each other and the `type`
//!   states no `#[tag(W)]`, and the tag shape otherwise, its tag of
//!   the bytes `W` states where it states one. A field whose type waits on a variable leaves which are
//!   built waiting, and the type stuck.
//! - It is stuck at a type variable, a sign, width or count not closed, a
//!   declared type the table does not hold, a field that is stuck, a size
//!   of `2^64` bytes or more, and a `type` that holds itself, or a `type`
//!   whose layout asks it, in a field not behind an address: the type of
//!   the field as declared is read for one (`holds_in_work`).
//!
//! The niche of a layout is the values one scalar in it cannot hold, at
//! its offset: an address cannot be zero, a tag past the last
//! constructor is none, and an unsigned field of a record, a constructor
//! or a tuple holds only the values the facts among its fields leave.
//! Each erased field is read once by decided arithmetic (`read_fact`),
//! at the arguments of its type; a fact or a difference of one unknown,
//! `natural` of an unsigned field, bounds that field or puts a value out,
//! and an `Equal` or its negation at the field's own type with a literal
//! is the same comparison through the view (`relation`). The values
//! left are an interval less some points (`Values`), and the niche leaves
//! out the longest run of the others, around the end where it must. A
//! fact the reading cannot read, as one that holds an unknown of the run,
//! leaves the layout stuck. A record takes the niche of its field that
//! leaves out the most values, the first of equals.
//!
//! Time: O(the nodes of the layout), each a step of the check; a record
//! with an unsigned field reads each of its erased fields once, and the
//! run left out is found in O(k log k) for `k` values put out. A call is
//! laid out once for each shape of its type while what it read holds
//! (`equation.rs`, One answer for each shape), so a `type` held by many
//! records is laid out once. Space: one value for each node.

use luminus_structures::{Integer, natural};
use luminus_terms::arithmetic::Form;
use luminus_terms::{Class, ConstructorNumber, Declaration, Kind, Known, Table};

use crate::built::Built;
use crate::class::Answer;
use crate::layer::{Aside, Converting};
use crate::layout_node::{LayoutField, LayoutNode, ScalarField, ScalarKind, flag};
use crate::numbers::Numeric;
use crate::reading::{Relation, StandsFor};
use crate::telescope::Telescope;
use crate::value::{Arguments, Elimination, Global, Local, Rigid, RigidNode, Value};
use luminus_work::layer::Nesting;
use luminus_work::run::{Refusal, Wrong};

/// Where the layout of a type of several constructors keeps its tag.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TagBytes {
    /// Where no field is: a tag at offset 0, or no tag.
    Outside,
    /// In the niche of the one field that takes bytes.
    Niche,
    /// The layout is not known.
    Unknown,
}

/// The bytes of a word of the target.
const WORD: u64 = 8;

/// The greatest alignment of a vector: what `malloc` gives on every
/// target, so a vector is laid out alike on each
/// (`language/compilation.md`, Layout).
const VECTOR_ALIGN: u64 = 16;

/// A vector type read at its arguments: the sign and the bytes of a
/// lane, and the count of its lanes, which the library's `count` gives.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct VectorShape {
    signed: bool,
    lane_bytes: u64,
    count: u64,
}

/// What a layout is written with: `layout` itself, `Layout`, the kind of
/// a scalar, its flag and the `Natural`, as values of the check.
#[derive(Clone, Copy)]
pub struct Words {
    call: RigidNode,
    layout: Rigid,
    kind: Rigid,
    flag: Rigid,
    natural: Rigid,
    /// Whether each layout found also gives its C reading
    /// (`crossing.rs`).
    pub crossing: bool,
}

/// What a layout stopped at, kept while `has_layout` asks (`copies.rs`):
/// each value it read that is not known.
#[derive(Clone, Default)]
pub struct Stuck {
    pub at: Vec<Value>,
}

/// What a walk of a layout carries: the `type`s whose layout asks the one
/// in work, and what the walk stopped at, where whoever asks keeps it.
pub struct Laying {
    pub in_work: Vec<Global>,
    pub stuck: Option<Stuck>,
}

impl Default for Laying {
    fn default() -> Self {
        Self::new()
    }
}

impl Laying {
    /// A walk that keeps nothing of where it stops.
    pub fn new() -> Self {
        Self {
            in_work: Vec::new(),
            stuck: None,
        }
    }

    /// A walk that keeps each value it stops at.
    pub fn keeping_stuck() -> Self {
        Self {
            in_work: Vec::new(),
            stuck: Some(Stuck::default()),
        }
    }
}

/// The values the facts among the fields of a record leave an unsigned
/// field of `width` bytes: those from `lowest` to `highest`, but those
/// in `out`.
#[derive(Clone, Debug)]
struct Values {
    width: u32,
    lowest: i128,
    highest: i128,
    out: Vec<i128>,
}

impl Values {
    /// Every value of the width.
    fn all(width: u32) -> Self {
        Self {
            width,
            lowest: 0,
            highest: (1i128 << (8 * width)) - 1,
            out: Vec::new(),
        }
    }

    fn at_least(&mut self, value: i128) {
        self.lowest = self.lowest.max(value);
    }

    fn at_most(&mut self, value: i128) {
        self.highest = self.highest.min(value);
    }

    fn not(&mut self, value: i128) {
        self.out.push(value);
    }

    /// The least range, around the end where it must, that holds every
    /// value left: it leaves out the longest run of values left out, the
    /// one that starts lowest of equals. None where every value is left,
    /// or none is. O(k log k) for the `k` values put out.
    fn niche(mut self) -> Option<Niche> {
        let total = 1i128 << (8 * self.width);
        let (lowest, highest) = (self.lowest, self.highest);
        if lowest > highest {
            return None;
        }
        self.out.retain(|value| (lowest..=highest).contains(value));
        self.out.sort_unstable();
        self.out.dedup();
        if self.out.len() as i128 == highest - lowest + 1 {
            return None;
        }
        // The run around the end, from past `highest` to before `lowest`,
        // taking the values put out next to either side.
        let mut out = &self.out[..];
        let mut start = highest + 1;
        let mut end = lowest + total - 1;
        while let [first, rest @ ..] = out
            && *first == end + 1 - total
        {
            end += 1;
            out = rest;
        }
        while let [rest @ .., last] = out
            && *last == start - 1
        {
            start -= 1;
            out = rest;
        }
        // Each run in between, (start, length).
        let mut runs = Vec::new();
        if end >= start {
            runs.push((start.rem_euclid(total), end - start + 1));
        }
        let mut at = 0;
        while at < out.len() {
            let first = out[at];
            let mut length = 1;
            while at + (length as usize) < out.len() && out[at + length as usize] == first + length
            {
                length += 1;
            }
            runs.push((first, length));
            at += length as usize;
        }
        let &(start, length) = runs
            .iter()
            .max_by(|one, other| one.1.cmp(&other.1).then(other.0.cmp(&one.0)))?;
        Some(Niche {
            offset: 0,
            width: self.width,
            low: (start + length).rem_euclid(total) as u128,
            high: (start - 1).rem_euclid(total) as u128,
        })
    }
}

/// An integer as an `i128`, held at `±2^100` past it: wider than any
/// fixed integer, so a bound past it bounds nothing.
fn saturated(value: &Integer) -> i128 {
    const HELD: i128 = 1 << 100;
    let (negative, magnitude) = value.parts();
    let mut number: i128 = 0;
    for &word in magnitude.iter().rev() {
        number = (number << 32) | i128::from(word);
        if number >= HELD {
            number = HELD;
            break;
        }
    }
    if negative { -number } else { number }
}

/// A layout found: its value, and what a record around it reads of it.
#[derive(Clone)]
pub struct Laid {
    value: Value,
    pub size: u64,
    align: u64,
    niche: Option<Niche>,
    /// How it crosses to C, where `Words::crossing` asked.
    pub c: Option<CType>,
}

/// The values a scalar of `width` bytes at `offset` holds: from `low` to
/// `high`, around the end where `high` is below `low`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Niche {
    offset: u64,
    width: u32,
    low: u128,
    high: u128,
}

impl Niche {
    /// The values of its width.
    fn total(self) -> u128 {
        1u128 << (8 * self.width)
    }

    /// How many values it leaves out.
    fn left_out(self) -> u128 {
        let total = self.total();
        let held = (self.high + total - self.low) % total + 1;
        total - held
    }
}

impl<'s> Converting<'_, 's> {
    /// Whether the type of a call of `layout` has a layout: none for any
    /// other value. The checker asks it of the some-type a cell is at
    /// (`language/memory.md`, A local with an address). O(the layout).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn lays_out(&mut self, call: Value) -> Result<Option<bool>, Wrong> {
        let Some(node) = self
            .force(call)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let Some(given) = node.arguments() else {
            return Ok(None);
        };
        if given.count() != 1 || !matches!(self.known_name(node.global()), Some(Known::Layout)) {
            return Ok(None);
        }
        let type_ = self
            .machine
            .region()
            .argument(given, 0)
            .ok_or(Wrong::malformed())?;
        let Some(words) = self.layout_words(node)? else {
            return Ok(None);
        };
        Ok(Some(self.laid(words, type_, &mut Laying::new())?.is_some()))
    }

    /// A call of `layout` at one type, computed; none where it is stuck
    /// or is no such call.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn layout_call(
        &mut self,
        member: RigidNode,
        runs: &[Arguments],
    ) -> Result<Option<Value>, Wrong> {
        let [run] = runs else {
            return Ok(None);
        };
        if run.count() != 1 {
            return Ok(None);
        }
        let type_ = self
            .machine
            .region()
            .argument(*run, 0)
            .ok_or(Wrong::malformed())?;
        let Some(words) = self.layout_words(member)? else {
            return Ok(None);
        };
        // An array and `Unaligned` hold the call at what they hold.
        if let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        {
            let given = node.given();
            let table = match self.known_name(node.global()) {
                Some(Known::Former { table, .. }) => table,
                _ => None,
            };
            let argument = |check: &Self, at: u32| {
                check
                    .machine
                    .region()
                    .argument(given, at)
                    .ok_or(Wrong::malformed())
            };
            match (table, given.count()) {
                (Some(Table::Array), 2) if !self.erased(type_)? => {
                    let element = self.layout_at(words, argument(self, 0)?)?;
                    let count = argument(self, 1)?;
                    return self
                        .laid_node(words, LayoutNode::Array { element, count })
                        .map(Some);
                }
                (Some(Table::Unaligned), 1) if !self.erased(type_)? => {
                    let inner = self.layout_at(words, argument(self, 0)?)?;
                    return self
                        .laid_node(words, LayoutNode::Unaligned { inner })
                        .map(Some);
                }
                _ => {}
            }
        }
        let mut laying = Laying::new();
        Ok(self.laid(words, type_, &mut laying)?.map(|laid| laid.value))
    }

    /// Where the layout of a type keeps its tag: where no field is (a
    /// tag at offset 0, or no tag), in the niche of a field, or not known.
    /// O(the layout).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    /// (`tags.rs`, a shell a tag is read through.)
    pub fn tag_bytes(&mut self, of: Value) -> Result<TagBytes, Wrong> {
        let Some(member) = self.layout_member()? else {
            return Ok(TagBytes::Unknown);
        };
        let Some(words) = self.layout_words(member)? else {
            return Ok(TagBytes::Unknown);
        };
        let Some(laid) = self.laid(words, of, &mut Laying::new())? else {
            return Ok(TagBytes::Unknown);
        };
        Ok(match self.layout_node(laid.value)? {
            Some(LayoutNode::Niche { .. }) => TagBytes::Niche,
            Some(_) => TagBytes::Outside,
            None => TagBytes::Unknown,
        })
    }
    /// Whether a type is known to be of class `ghost` or `tracked`.
    fn erased(&mut self, type_: Value) -> Result<bool, Wrong> {
        Ok(self.in_program(type_)? == Some(Answer::No))
    }

    /// Whether a value of a type is in the program; none where its class
    /// waits on an unknown, which a comparison that asked waits on.
    pub(crate) fn in_program(&mut self, type_: Value) -> Result<Option<Answer>, Wrong> {
        match self.class_of(type_) {
            Ok(class) => Ok(Some(class.in_program)),
            Err(Refusal::Stuck(_)) => Ok(None),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
        }
    }

    /// The call of `layout` at a type, as a value.
    fn layout_at(&mut self, words: Words, type_: Value) -> Result<Value, Wrong> {
        let function = Value::Rigid(self.machine.rigid_member(words.call.mention()));
        let arguments = self.machine.run_of(&[type_]);
        Ok(self.evaluating(|machine, work| {
            machine.eliminate_value(work, function, Elimination::Apply(arguments))
        })?)
    }

    /// `Layout`, the kind of a scalar, its flag and the `Natural`, read
    /// off the type of `layout` and the fields of `.Scalar`, which
    /// `known.rs` checked.
    pub(crate) fn layout_words(&mut self, call: RigidNode) -> Result<Option<Words>, Wrong> {
        let declared =
            self.evaluating(|machine, work| machine.declared_type(work, call.mention()))?;
        let Some(closure) = self.weak_head(declared)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        self.bind(&mut telescope)?;
        let result = self.result(&telescope)?;
        let Some(layout) = self.weak_head(result)?.as_it_stands().rigid() else {
            return Ok(None);
        };
        let shapes = LayoutNode::<Value>::SHAPES;
        let kind = self.field_former(layout, shaped(shapes, LayoutField::Scalar))?;
        let natural = self.field_former(layout, shaped(shapes, LayoutField::Number))?;
        let (Some(kind), Some(natural)) = (kind, natural) else {
            return Ok(None);
        };
        let shapes = ScalarKind::<Value>::SHAPES;
        let Some(flag) = self.field_former(kind, shaped(shapes, ScalarField::Flag))? else {
            return Ok(None);
        };
        Ok(Some(Words {
            call,
            layout,
            kind,
            flag,
            natural,
            crossing: false,
        }))
    }

    /// The former at the head of a field of a constructor of a `type`
    /// of no binder, the constructor and the field by their places.
    fn field_former(
        &mut self,
        former: Rigid,
        place: Option<(ConstructorNumber, u32)>,
    ) -> Result<Option<Rigid>, Wrong> {
        let Some((constructor, field)) = place else {
            return Ok(None);
        };
        let node = self.machine.region()[former];
        let mentions = self
            .machine
            .constructor_mentions(&*self.writer, node.mention());
        let mention = *constructor.item(&mentions).ok_or(Wrong::malformed())?;
        let (Some(mut telescope), _) = self.fields_of(node, mention)? else {
            return Ok(None);
        };
        let mut position = 0;
        while telescope.given() < telescope.count() {
            if position == field {
                let type_ = self.parameter(&telescope)?;
                return Ok(match self.weak_head(type_)? {
                    Value::Rigid(rigid) => Some(rigid),
                    Value::Sort(..)
                    | Value::Constructed(_)
                    | Value::FunctionType(_)
                    | Value::Function(_)
                    | Value::TupleType(_)
                    | Value::Tuple(_)
                    | Value::Local(_)
                    | Value::Unknown(_)
                    | Value::Neutral(_)
                    | Value::Suspended(_)
                    | Value::Over(_)
                    | Value::Literal(_) => None,
                });
            }
            self.bind(&mut telescope)?;
            position += 1;
        }
        Ok(None)
    }

    /// A node of `Layout`.
    fn laid_node(&mut self, words: Words, node: LayoutNode<Value>) -> Result<Value, Wrong> {
        self.layout_value(words.layout, node)
    }

    /// A closed `Natural` of this value.
    fn laid_number(&mut self, words: Words, number: u128) -> Result<Value, Wrong> {
        let low = number as u64;
        let high = (number >> 64) as u64;
        let mut digits = natural::from_word(low);
        if high != 0 {
            digits = natural::sum(
                &digits,
                &natural::shifted_left(&natural::from_word(high), 64),
            );
        }
        Ok(self.machine.number(words.natural, &digits)?)
    }

    /// `.Scalar(kind, size, size)`, the kind with whether a number is
    /// signed.
    fn laid_scalar(
        &mut self,
        words: Words,
        kind: ScalarKind<bool>,
        (size, align): (u64, u64),
        niche: Option<Niche>,
        c: CType,
    ) -> Result<Laid, Wrong> {
        let kind = match kind {
            ScalarKind::Number { signed } => {
                let flag_former = self.machine.region()[words.flag];
                let signed = self.evaluating(|machine, work| {
                    machine.constructed(work, flag_former, flag(signed), Arguments::NONE)
                })?;
                ScalarKind::Number { signed }
            }
            ScalarKind::Byte {} => ScalarKind::Byte {},
            ScalarKind::Address {} => ScalarKind::Address {},
            ScalarKind::Code {} => ScalarKind::Code {},
        };
        let kind = self.scalar_kind_value(words.kind, kind)?;
        let size_value = self.laid_number(words, u128::from(size))?;
        let align_value = match align == size {
            true => size_value,
            false => self.laid_number(words, u128::from(align))?,
        };
        let value = self.laid_node(
            words,
            LayoutNode::Scalar {
                kind,
                size: size_value,
                align: align_value,
            },
        )?;
        Ok(Laid {
            value,
            size,
            align,
            niche,
            c: words.crossing.then_some(c),
        })
    }

    /// The layout of a record of no byte: what a type of class `ghost` or
    /// `tracked` is, with its one link `.Erased(.End)` or none.
    fn laid_empty(&mut self, words: Words, erased: bool) -> Result<Laid, Wrong> {
        let mut fields = self.laid_node(words, LayoutNode::End {})?;
        if erased {
            fields = self.laid_node(words, LayoutNode::Erased { rest: fields })?;
        }
        let zero = self.laid_number(words, 0)?;
        let one = self.laid_number(words, 1)?;
        let value = self.laid_node(
            words,
            LayoutNode::Record {
                fields,
                size: zero,
                align: one,
            },
        )?;
        Ok(Laid {
            value,
            size: 0,
            align: 1,
            niche: None,
            c: words.crossing.then(|| CType::Record(Vec::new())),
        })
    }

    /// The layout of a type, with its size, alignment and niche; none
    /// where it is stuck. `laying` holds the `type`s whose layout asks
    /// this one, and what it stopped at where that is kept.
    pub(crate) fn laid(
        &mut self,
        words: Words,
        type_: Value,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        self.nested(|check| check.laid_here(words, type_, laying))
    }

    fn laid_here(
        &mut self,
        words: Words,
        type_: Value,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        self.machine.step()?;
        let type_ = self.weak_head(type_)?;
        if type_.as_it_stands().sort_parts().is_some() {
            return self.laid_empty(words, true).map(Some);
        }
        match self.in_program(type_)? {
            None | Some(Answer::Maybe) => return Ok(Self::stuck_on(laying, type_)),
            Some(Answer::No) => return self.laid_empty(words, true).map(Some),
            Some(Answer::Yes) => {}
        }
        match type_ {
            Value::FunctionType(closure) => {
                let telescope = self.telescope_of(closure)?;
                // A kind not stated is read off the function type.
                match self.telescope_kind(&telescope) {
                    Ok(Kind::Runs) => self
                        .laid_scalar(
                            words,
                            ScalarKind::Code {},
                            (WORD, WORD),
                            None,
                            CType::Address,
                        )
                        .map(Some),
                    Ok(_) => Ok(None),
                    Err(Refusal::Stuck(_)) => Ok(None),
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
                }
            }
            Value::TupleType(closure) => {
                let telescope = self.telescope_of(closure)?;
                self.laid_record(words, telescope, None, laying)
            }
            Value::Rigid(rigid) => self.laid_former(words, type_, rigid, laying),
            Value::Sort(..)
            | Value::Constructed(_)
            | Value::Function(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => Ok(Self::stuck_on(laying, type_)),
        }
    }

    /// `count(lanes)` of a vector type at its weak head, the count of its
    /// lanes as the library computes it, as a value; none for any other
    /// type.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn lanes_counted(&mut self, type_: Value) -> Result<Option<Value>, Wrong> {
        let Some((node, count)) = self.vector_former(type_)? else {
            return Ok(None);
        };
        let lanes = self.weak_argument(node, 2)?;
        let count = self.count_member(node, count)?;
        Ok(Some(self.applied_to(count, &[lanes])?))
    }

    /// The constructor of the lanes of a vector type whose count is
    /// `wanted`, as a value; none where no constructor has that count,
    /// and for a type that is no vector. Each constructor of the type of
    /// `count`'s binder is counted by `count`. O(the constructors).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn lanes_of_count(&mut self, type_: Value, wanted: u64) -> Result<Option<Value>, Wrong> {
        let Some((node, count)) = self.vector_former(type_)? else {
            return Ok(None);
        };
        let count = self.count_member(node, count)?;
        let type_of_count = self.type_of_count(count)?;
        let Some(closure) = self
            .weak_head(type_of_count)?
            .as_it_stands()
            .function_type()
        else {
            return Ok(None);
        };
        let telescope = self.telescope_of(closure)?;
        let lanes_type = self.parameter(&telescope)?;
        let Some(lanes) = self
            .weak_head(lanes_type)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let mention = lanes.mention();
        let constructors = self
            .machine
            .constructor_mentions(&*self.writer, mention)
            .len();
        for number in ConstructorNumber::each(constructors) {
            let value = self.evaluating(|machine, work| {
                machine.constructed(work, lanes, number, Arguments::NONE)
            })?;
            if self.counted(count, value)? == Some(wanted) {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// The former of a vector at the weak head of a type, with the member
    /// `count` its row names.
    fn vector_former(
        &mut self,
        type_: Value,
    ) -> Result<Option<(RigidNode, luminus_terms::Target)>, Wrong> {
        let Some(node) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        Ok(match self.known_name(node.global()) {
            Some(Known::Former {
                table: Some(Table::Vector { count }),
                ..
            }) if node.given().count() == 3 => Some((node, count)),
            _ => None,
        })
    }

    /// The argument of a former at a place, at its weak head.
    fn weak_argument(&mut self, node: RigidNode, at: usize) -> Result<Value, Wrong> {
        let value = self.argument_at(node.given(), at as u32)?;
        self.weak_head(value)
    }

    /// `count` as the row of a vector former names it, read under the
    /// reading of the former's mention.
    fn count_member(
        &mut self,
        node: RigidNode,
        count: luminus_terms::Target,
    ) -> Result<Value, Wrong> {
        let count = self.companion(node.global(), count)?;
        let mention = self.machine.unsited(count, node.mention().reading())?;
        Ok(self.evaluating(|machine, work| machine.member(work, mention))?)
    }

    /// The type of the member `count` is, a function of the lanes.
    fn type_of_count(&mut self, count: Value) -> Result<Value, Wrong> {
        let Some(neutral) = count.as_it_stands().neutral() else {
            return Err(Wrong::malformed());
        };
        let Some(mention) = self.machine.region()[neutral].head().definition() else {
            return Err(Wrong::malformed());
        };
        Ok(self.evaluating(|machine, work| machine.declared_type(work, mention))?)
    }

    /// The count `count` computes of lanes, where it is a closed number.
    fn counted(&mut self, count: Value, lanes: Value) -> Result<Option<u64>, Wrong> {
        let counted = self.applied_to(count, &[lanes])?;
        Ok(match self.closed_integer(counted)? {
            Some((false, magnitude)) => natural::to_word(&magnitude),
            _ => None,
        })
    }

    /// The vector of a former of the table at its three arguments: the
    /// sign and the width by their constructors, as an integer's are
    /// (`numbers.rs`, `numeric`), and the count of the lanes computed by
    /// `count`, the member the row names, so the count of each
    /// constructor of the lanes is the library's alone. The value it
    /// stops at where one is not known.
    fn vector_shape(
        &mut self,
        node: RigidNode,
        count: luminus_terms::Target,
    ) -> Result<Result<VectorShape, Value>, Wrong> {
        let sign = self.weak_argument(node, 0)?;
        let width = self.weak_argument(node, 1)?;
        let lanes = self.weak_argument(node, 2)?;
        let Some(sign) = self
            .evaluating(|machine, work| machine.constructor_of(work, sign))?
            .and_then(|node| crate::enumerations::Sign::of_number(node.number()))
        else {
            return Ok(Err(sign));
        };
        let Some(width) = self
            .evaluating(|machine, work| machine.constructor_of(work, width))?
            .and_then(|node| crate::enumerations::Width::of_number(node.number()))
        else {
            return Ok(Err(width));
        };
        let count = self.count_member(node, count)?;
        let Some(count) = self.counted(count, lanes)? else {
            return Ok(Err(lanes));
        };
        Ok(Ok(VectorShape {
            signed: sign == crate::enumerations::Sign::Signed,
            lane_bytes: u64::from(width.bits() / 8),
            count,
        }))
    }

    /// A layout stopped at a value that is not known: kept for whoever
    /// asks what it waits on (`copies.rs`, `has_layout`).
    fn stuck_on(laying: &mut Laying, value: Value) -> Option<Laid> {
        if let Some(stuck) = &mut laying.stuck {
            stuck.at.push(value);
        }
        None
    }

    /// The layout of a former applied to its arguments.
    fn laid_former(
        &mut self,
        words: Words,
        type_: Value,
        rigid: Rigid,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        let node = self.machine.region()[rigid];
        let global = node.global();
        let given = node.given();
        let argument = |check: &Self, at: u32| {
            check
                .machine
                .region()
                .argument(given, at)
                .ok_or(Wrong::malformed())
        };
        match self.known_name(global) {
            Some(Known::FixedInteger { .. }) => {
                return match self.numeric(type_) {
                    Ok(Numeric::Fixed {
                        signed: Some(signed),
                        bits: Some(bits),
                    }) => {
                        let bytes = u64::from(bits / 8);
                        let c = CType::Number {
                            bytes: bytes as u8,
                            signed,
                        };
                        self.laid_scalar(
                            words,
                            ScalarKind::Number { signed },
                            (bytes, bytes),
                            None,
                            c,
                        )
                        .map(Some)
                    }
                    Err(Refusal::Stuck(_)) => Ok(None),
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong),
                    Ok(_) => Ok(Self::stuck_on(laying, type_)),
                };
            }
            Some(Known::Former { table, .. }) => {
                let Some(table) = table else {
                    return Ok(None);
                };
                return match (table, given.count()) {
                    (Table::Byte, 0) => self
                        .laid_scalar(words, ScalarKind::Byte {}, (1, 1), None, CType::Byte)
                        .map(Some),
                    (Table::Address, 1) => {
                        let niche = Niche {
                            offset: 0,
                            width: 8,
                            low: 1,
                            high: u128::from(u64::MAX),
                        };
                        self.laid_scalar(
                            words,
                            ScalarKind::Address {},
                            (WORD, WORD),
                            Some(niche),
                            CType::Address,
                        )
                        .map(Some)
                    }
                    (Table::Array, 2) => {
                        let count = argument(self, 1)?;
                        let Some((false, magnitude)) = self.closed_integer(count)? else {
                            return Ok(Self::stuck_on(laying, count));
                        };
                        let Some(count_word) = natural::to_word(&magnitude) else {
                            return Ok(None);
                        };
                        let Some(element) = self.laid(words, argument(self, 0)?, laying)? else {
                            return Ok(None);
                        };
                        let Some(size) = element.size.checked_mul(count_word) else {
                            return Ok(None);
                        };
                        let value = self.laid_node(
                            words,
                            LayoutNode::Array {
                                element: element.value,
                                count,
                            },
                        )?;
                        let c = element
                            .c
                            .map(|element| CType::Array(Box::new(element), count_word));
                        Ok(Some(Laid {
                            value,
                            size,
                            align: element.align,
                            niche: None,
                            c,
                        }))
                    }
                    (Table::Unaligned, 1) => {
                        let Some(inner) = self.laid(words, argument(self, 0)?, laying)? else {
                            return Ok(None);
                        };
                        let value =
                            self.laid_node(words, LayoutNode::Unaligned { inner: inner.value })?;
                        Ok(Some(Laid {
                            value,
                            size: inner.size,
                            align: 1,
                            niche: inner.niche,
                            c: inner.c.map(|inner| CType::Unaligned(Box::new(inner))),
                        }))
                    }
                    (Table::Float, 1) => {
                        let precision = self.weak_head(argument(self, 0)?)?;
                        let read = self
                            .evaluating(|machine, work| machine.constructor_of(work, precision))?;
                        let Some(precision) = read.and_then(|node| {
                            crate::enumerations::Precision::of_number(node.number())
                        }) else {
                            return Ok(Self::stuck_on(laying, precision));
                        };
                        let bytes = precision.bytes();
                        let c = CType::Float { bytes: bytes as u8 };
                        self.laid_scalar(
                            words,
                            ScalarKind::Number { signed: false },
                            (bytes, bytes),
                            None,
                            c,
                        )
                        .map(Some)
                    }
                    (Table::Vector { count }, 3) => {
                        let shape = match self.vector_shape(node, count)? {
                            Ok(shape) => shape,
                            Err(stuck) => return Ok(Self::stuck_on(laying, stuck)),
                        };
                        // The unsigned number its bytes spell, as a
                        // float is, at the lesser of its size and 16.
                        let size = shape.lane_bytes * shape.count;
                        let c = CType::Vector {
                            lane_bytes: shape.lane_bytes as u8,
                            count: shape.count,
                            signed: shape.signed,
                        };
                        self.laid_scalar(
                            words,
                            ScalarKind::Number { signed: false },
                            (size, size.min(VECTOR_ALIGN)),
                            None,
                            c,
                        )
                        .map(Some)
                    }
                    _ => Ok(None),
                };
            }
            _ => {}
        }
        if !self
            .machine
            .declaration(&*self.writer, global)
            .and_then(Declaration::former)
            .is_some()
        {
            // A declared type the table does not hold.
            return Ok(None);
        }
        laying.in_work.push(global);
        let laid = self.laid_type(words, node, laying);
        laying.in_work.pop();
        laid
    }

    /// The layout of a `type` at its arguments.
    fn laid_type(
        &mut self,
        words: Words,
        node: RigidNode,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        let global = node.global();
        let constructors = self
            .machine
            .constructor_mentions(&*self.writer, node.mention());
        let declared = self.declared_former(global)?;
        // Whether some layout holds wherever the type is used asks no
        // decision of what waits: a constructor whose building waits on a
        // variable may be built there, and is laid out (`copies.rs`,
        // `has_layout`).
        let waiting = match laying.stuck {
            Some(_) => Waiting::MayBeBuilt,
            None => Waiting::Waits,
        };
        let laid = match self.constructors_laid(node, waiting) {
            Ok(laid) => laid,
            Err(Refusal::Stuck(_)) => return Ok(None),
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
        };
        let needs_tag = match laid {
            None => {
                if laying.stuck.is_some() {
                    let type_ = self.evaluating(|machine, work| machine.member_at(work, node))?;
                    Self::stuck_on(laying, type_);
                }
                return Ok(None);
            }
            Some(ConstructorsLaid::Empty) => return self.laid_empty(words, false).map(Some),
            Some(ConstructorsLaid::Alone(alone)) => {
                return self.laid_constructor_record(words, node, declared, alone, laying);
            }
            Some(ConstructorsLaid::Untagged(_)) => false,
            Some(ConstructorsLaid::Tagged) => true,
        };
        let mut records = Vec::with_capacity(constructors.len());
        for number in 0..constructors.len() {
            match self.laid_constructor_record(words, node, declared, number, laying)? {
                Some(record) => records.push(record),
                None => return Ok(None),
            }
        }
        let tag = match self.machine.declaration(&*self.writer, global) {
            Some(Declaration::Former { tag, .. }) => tag.map(luminus_terms::TagWidth::bytes),
            _ => None,
        };
        self.laid_choices(words, &records, needs_tag, tag)
    }

    /// How the constructors of a `type` lie in memory at its arguments
    /// (`language/compilation.md`, Layout): the one decision the layout
    /// lays a `type` out by, and the judgments that read what a value
    /// holds in memory read it by (`judgment.rs`, `NoSize`, `Plain`), so no
    /// judgment says of a shape what its layout does not. None where it
    /// waits on a variable, read as `waiting` says. O(the constructors),
    /// each asked whether it can be built (`built.rs`), and whether the
    /// type needs a tag, kept for each former (`needs_tag`).
    ///
    /// # Errors
    ///
    /// The unknown what it reads waits on, and the bound.
    pub(crate) fn constructors_laid(
        &mut self,
        node: RigidNode,
        waiting: Waiting,
    ) -> Result<Option<ConstructorsLaid>, Refusal> {
        let count = self
            .machine
            .constructor_mentions(&*self.writer, node.mention())
            .len();
        match count {
            0 => return Ok(Some(ConstructorsLaid::Empty)),
            1 => return Ok(Some(ConstructorsLaid::Alone(0))),
            _ => {}
        }
        let built = self.constructors_built(node)?;
        let counted = |which: Built| built.iter().filter(|&&each| each == which).count();
        let (yes, waits) = match waiting {
            Waiting::MayBeBuilt => (counted(Built::Yes) + counted(Built::Waits), 0),
            Waiting::Waits => (counted(Built::Yes), counted(Built::Waits)),
        };
        Ok(match (yes, waits) {
            (0, 0) => Some(ConstructorsLaid::Empty),
            (1, 0) => {
                let alone = built.iter().position(|&each| each != Built::Never);
                Some(ConstructorsLaid::Alone(alone.ok_or(Wrong::malformed())?))
            }
            (2.., _) => match self.needs_tag(node.global())? {
                true => Some(ConstructorsLaid::Tagged),
                false => Some(ConstructorsLaid::Untagged(
                    built.iter().map(|&each| each != Built::Never).collect(),
                )),
            },
            _ => None,
        })
    }

    /// The records of several constructors: with no tag, in the niche
    /// shape, or in the tag shape.
    fn laid_choices(
        &mut self,
        words: Words,
        records: &[Laid],
        needs_tag: bool,
        stated: Option<u8>,
    ) -> Result<Option<Laid>, Wrong> {
        let align = records.iter().map(|record| record.align).max().unwrap_or(1);
        let largest = records.iter().map(|record| record.size).max().unwrap_or(0);
        let mut chain = self.laid_node(
            words,
            LayoutNode::Last {
                record: records[records.len() - 1].value,
            },
        )?;
        for record in records[..records.len() - 1].iter().rev() {
            chain = self.laid_node(
                words,
                LayoutNode::Choice {
                    record: record.value,
                    rest: chain,
                },
            )?;
        }
        if !needs_tag {
            let Some(size) = round_up(largest, align) else {
                return Ok(None);
            };
            let node = LayoutNode::Untagged {
                constructors: chain,
                size: self.laid_number(words, u128::from(size))?,
                align: self.laid_number(words, u128::from(align))?,
            };
            let value = self.laid_node(words, node)?;
            return Ok(Some(Laid {
                value,
                size,
                align,
                niche: None,
                c: variant(words, records, size, align, 0),
            }));
        }
        let others = (records.len() - 1) as u128;
        let with_bytes: Vec<usize> = (0..records.len())
            .filter(|&at| records[at].size > 0)
            .collect();
        // `#[tag(W)]` keeps the tag shape where the niche would apply.
        if stated.is_none()
            && let [held] = with_bytes[..]
            && let Some(niche) = records[held].niche
            && niche.left_out() >= others
        {
            let total = niche.total();
            let low = (niche.low + total - others % total) % total;
            let Some(size) = round_up(records[held].size, align) else {
                return Ok(None);
            };
            let node = LayoutNode::Niche {
                constructors: chain,
                held: self.laid_number(words, held as u128)?,
                at: self.laid_number(words, u128::from(niche.offset))?,
                width: self.laid_number(words, u128::from(niche.width))?,
                low: self.laid_number(words, low)?,
                size: self.laid_number(words, u128::from(size))?,
                align: self.laid_number(words, u128::from(align))?,
            };
            let value = self.laid_node(words, node)?;
            // The values left out of the niche are the other constructors,
            // so a record of one address alone crosses as the address
            // that may be null (`language/compilation.md`, Declared
            // functions).
            let c = match &records[held].c {
                Some(CType::Record(fields)) if fields[..] == [CType::Address] => {
                    Some(CType::Address)
                }
                _ => variant(words, records, size, align, 0),
            };
            return Ok(Some(Laid {
                value,
                size,
                align,
                niche: Some(Niche { low, ..niche }),
                c,
            }));
        }
        let last = others;
        let tag: u32 = match (stated, last) {
            // A stated tag that does not hold the last constructor lays
            // nothing out.
            (Some(bytes), _) if last >> (8 * u32::from(bytes)) != 0 => return Ok(None),
            (Some(bytes), _) => u32::from(bytes),
            (None, 0..=0xff) => 1,
            (None, 0x100..=0xffff) => 2,
            (None, 0x1_0000..=0xffff_ffff) => 4,
            (None, _) => 8,
        };
        let align = align.max(u64::from(tag));
        let Some(start) = round_up(
            u64::from(tag),
            records.iter().map(|record| record.align).max().unwrap_or(1),
        ) else {
            return Ok(None);
        };
        let Some(size) = start
            .checked_add(largest)
            .and_then(|end| round_up(end, align))
        else {
            return Ok(None);
        };
        let node = LayoutNode::Tagged {
            constructors: chain,
            tag: self.laid_number(words, u128::from(tag))?,
            start: self.laid_number(words, u128::from(start))?,
            size: self.laid_number(words, u128::from(size))?,
            align: self.laid_number(words, u128::from(align))?,
        };
        let value = self.laid_node(words, node)?;
        Ok(Some(Laid {
            value,
            size,
            align,
            c: variant(words, records, size, align, tag),
            niche: Some(Niche {
                offset: 0,
                width: tag,
                low: 0,
                high: last,
            }),
        }))
    }

    /// Whether the type of a field, as its `type` declares it, holds a
    /// `type` whose layout is in work, at any depth of the arguments of
    /// its formers and of the fields of its tuple types, but behind an
    /// address: such a type holds itself and has no size. O(the nodes of
    /// the type read), on a stack of its own.
    fn holds_in_work(&mut self, type_: Value, in_work: &[Global]) -> Result<bool, Wrong> {
        let mut work = vec![type_];
        while let Some(at) = work.pop() {
            self.machine.step()?;
            match self.weak_head(at)? {
                Value::Rigid(rigid) => {
                    let node = self.machine.region()[rigid];
                    let global = node.global();
                    if in_work
                        .iter()
                        .any(|&outer| self.machine.same_global(outer, global))
                    {
                        return Ok(true);
                    }
                    if matches!(
                        self.known_name(global),
                        Some(Known::Former {
                            table: Some(Table::Address),
                            ..
                        })
                    ) {
                        continue;
                    }
                    let given = node.given();
                    for position in 0..given.count() {
                        work.push(
                            self.machine
                                .region()
                                .argument(given, position)
                                .ok_or(Wrong::malformed())?,
                        );
                    }
                }
                Value::TupleType(closure) => {
                    let mut telescope = self.telescope_of(closure)?;
                    work.extend(
                        self.open_binders(&mut telescope)?
                            .into_iter()
                            .map(|(type_, _)| type_),
                    );
                }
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
                | Value::Literal(_) => {}
            }
        }
        Ok(false)
    }

    /// Narrows the values of the unsigned fields by what a fact among
    /// the fields says, read by decided arithmetic: each fact or
    /// difference of one unknown, `natural` of an unsigned field, and an
    /// `Equal` or its negation at the field's own type of the field and
    /// a closed value, the same comparison through the view. False where
    /// the fact meets an unknown of whoever runs the rules.
    fn narrowed(
        &mut self,
        fact: Value,
        variables: &[Local],
        values: &mut [Option<Values>],
    ) -> Result<bool, Wrong> {
        let field_of = |check: &mut Self, side: Value| -> Result<_, Wrong> {
            let side = check.evaluating(|machine, work| machine.force(work, side))?;
            Ok(variables
                .iter()
                .position(|&variable| Value::from(variable) == side))
        };
        if let Some(relation) = self.relation(fact)? {
            let sides = [
                (relation.left, relation.right),
                (relation.right, relation.left),
            ];
            for (field, other) in sides {
                let (Some(field), Some(number)) =
                    (field_of(self, field)?, self.word_number(other)?)
                else {
                    continue;
                };
                if let Some(values) = values[field].as_mut() {
                    match relation.relation {
                        Relation::Differ => values.not(number),
                        Relation::Equal | Relation::NotDiffer => {
                            values.at_least(number);
                            values.at_most(number);
                        }
                    }
                }
                return Ok(true);
            }
            return Ok(true);
        }
        let Some(reading) = self.read_fact(fact)? else {
            return Ok(false);
        };
        // The field whose number each unknown is.
        let mut fields = Vec::with_capacity(reading.unknowns.len());
        for stands in &reading.unknowns {
            let mut found = None;
            if let StandsFor::Natural(atom) = stands {
                for (field, &variable) in variables.iter().enumerate() {
                    if values[field].is_some() && self.reads_number_of(*atom, variable.into())? {
                        found = Some(field);
                        break;
                    }
                }
            }
            fields.push(found);
        }
        let of_one = |form: &Form| match form.terms[..] {
            [(unknown, ref coefficient)] => fields[unknown as usize]
                .map(|field| (field, saturated(coefficient), saturated(&form.constant))),
            _ => None,
        };
        for (at, form) in reading.problem.facts.iter().enumerate() {
            if reading.problem.is_strict(at) {
                continue;
            }
            // `a·x + b >= 0`.
            if let Some((field, a, b)) = of_one(form)
                && let Some(values) = values[field].as_mut()
            {
                if a > 0 {
                    values.at_least((-b).div_euclid(a) + i128::from((-b).rem_euclid(a) != 0));
                } else {
                    values.at_most(b.div_euclid(-a));
                }
            }
        }
        for form in &reading.problem.differences {
            // `a·x + b != 0`.
            if let Some((field, a, b)) = of_one(form)
                && let Some(values) = values[field].as_mut()
                && (-b).rem_euclid(a) == 0
            {
                values.not((-b).div_euclid(a));
            }
        }
        Ok(true)
    }

    /// The number of a literal of a fixed integer type at or above zero.
    fn word_number(&mut self, value: Value) -> Result<Option<i128>, Wrong> {
        let Some(literal) = self
            .evaluating(|machine, work| machine.force(work, value))?
            .as_it_stands()
            .literal()
        else {
            return Ok(None);
        };
        let Some((_, false, magnitude)) = self.machine.region()[literal].word() else {
            return Ok(None);
        };
        let words = self.machine.region().words(magnitude).to_vec();
        Ok(Some(saturated(&Integer::from_natural(&words))))
    }

    /// The `type` of a former with each binder of its type a variable:
    /// its fields read as they are declared.
    fn declared_former(&mut self, global: Global) -> Result<RigidNode, Wrong> {
        let mention = self.machine.by_rule(global)?;
        let declared = self.evaluating(|machine, work| machine.declared_type(work, mention))?;
        let arguments = match self.weak_head(declared)?.as_it_stands().function_type() {
            Some(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                self.open_binders(&mut telescope)?;
                Some(self.given(&telescope))
            }
            None => None,
        };
        Ok(RigidNode::new(mention, arguments))
    }

    /// The record of constructor `number` of a `type` at its arguments,
    /// its fields erased as the `type` declares them.
    fn laid_constructor_record(
        &mut self,
        words: Words,
        node: RigidNode,
        declared: RigidNode,
        number: usize,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        let constructors = self
            .machine
            .constructor_mentions(&*self.writer, node.mention());
        let constructor = *constructors.get(number).ok_or(Wrong::malformed())?;
        let (Some(telescope), _) = self.fields_of(node, constructor)? else {
            return self.laid_empty(words, false).map(Some);
        };
        let generic = self
            .machine
            .constructor_mentions(&*self.writer, declared.mention());
        let generic = *generic.get(number).ok_or(Wrong::malformed())?;
        let (declared, _) = self.fields_of(declared, generic)?;
        self.laid_record(words, telescope, declared, laying)
    }

    /// The record of the fields of a telescope, each erased where it is
    /// held at `ghost` or `tracked` or where its type is of such a class
    /// in `declared`, the same fields as the `type` declares them.
    fn laid_record(
        &mut self,
        words: Words,
        mut telescope: Telescope,
        mut declared: Option<Telescope>,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        let mut fields: Vec<Option<Laid>> = Vec::new();
        // The variable of each field, the types of those with no byte,
        // and the width of each unsigned integer, for the niches its
        // facts leave.
        let mut variables = Vec::new();
        let mut facts = Vec::new();
        let mut unsigned = Vec::new();
        while telescope.given() < telescope.count() {
            let binder = self.next_binder(&telescope)?;
            let type_ = self.parameter(&telescope)?;
            let class_type = match &declared {
                Some(declared) => self.parameter(declared)?,
                None => type_,
            };
            if declared.is_some() && self.holds_in_work(class_type, &laying.in_work)? {
                return Ok(None);
            }
            let held_erased = matches!(binder.mark, Some(Class::Ghost | Class::Tracked));
            let erased = held_erased
                || match self.in_program(class_type)? {
                    Some(Answer::No) => true,
                    Some(_) => false,
                    // Whether the field is in the program waits on what
                    // its type reads, as the class of a whole type does.
                    None => return Ok(Self::stuck_on(laying, class_type)),
                };
            if erased {
                fields.push(None);
                facts.push(type_);
                unsigned.push(None);
            } else {
                match self.laid(words, type_, laying)? {
                    Some(laid) => fields.push(Some(laid)),
                    None => return Ok(None),
                }
                unsigned.push(match self.numeric(type_) {
                    Ok(Numeric::Fixed {
                        signed: Some(false),
                        bits: Some(bits),
                    }) => Some(bits / 8),
                    _ => None,
                });
            }
            variables.push(self.bind(&mut telescope)?);
            if let Some(declared) = declared.as_mut() {
                self.bind(declared)?;
            }
        }
        // The values of each unsigned field the facts among the fields
        // leave, read by decided arithmetic.
        if unsigned.iter().any(Option::is_some) {
            let mut values: Vec<Option<Values>> = unsigned
                .iter()
                .map(|width| width.map(Values::all))
                .collect();
            for fact in facts {
                if !self.narrowed(fact, &variables, &mut values)? {
                    return Ok(Self::stuck_on(laying, fact));
                }
            }
            for (field, values) in fields.iter_mut().zip(values) {
                if let (Some(field), Some(values)) = (field.as_mut(), values) {
                    field.niche = values.niche();
                }
            }
        }
        let mut offset = 0u64;
        let mut align = 1u64;
        let mut offsets = Vec::with_capacity(fields.len());
        let mut niche: Option<Niche> = None;
        for field in &fields {
            let Some(field) = field else {
                offsets.push(0);
                continue;
            };
            let Some(at) = round_up(offset, field.align) else {
                return Ok(None);
            };
            offsets.push(at);
            if let Some(inner) = field.niche
                && niche.is_none_or(|best| inner.left_out() > best.left_out())
            {
                niche = Some(Niche {
                    offset: at + inner.offset,
                    ..inner
                });
            }
            let Some(end) = at.checked_add(field.size) else {
                return Ok(None);
            };
            offset = end;
            align = align.max(field.align);
        }
        let Some(size) = round_up(offset, align) else {
            return Ok(None);
        };
        let mut chain = self.laid_node(words, LayoutNode::End {})?;
        for (field, at) in fields.iter().zip(&offsets).rev() {
            chain = match field {
                Some(field) => {
                    let at = self.laid_number(words, u128::from(*at))?;
                    self.laid_node(
                        words,
                        LayoutNode::Field {
                            offset: at,
                            layout: field.value,
                            rest: chain,
                        },
                    )?
                }
                None => self.laid_node(words, LayoutNode::Erased { rest: chain })?,
            };
        }
        let size_value = self.laid_number(words, u128::from(size))?;
        let align_value = self.laid_number(words, u128::from(align))?;
        let value = self.laid_node(
            words,
            LayoutNode::Record {
                fields: chain,
                size: size_value,
                align: align_value,
            },
        )?;
        // A C struct has the fields with bytes, in order.
        let c = if words.crossing {
            fields
                .iter()
                .flatten()
                .filter(|field| field.size > 0)
                .map(|field| field.c.clone())
                .collect::<Option<Vec<_>>>()
                .map(CType::Record)
        } else {
            None
        };
        Ok(Some(Laid {
            value,
            size,
            align,
            niche,
            c,
        }))
    }
}

/// How a value of several constructors crosses to C, where `words` asks:
/// the C struct of its layout, read off the records, the bytes and the
/// tag that fix it.
fn variant(words: Words, records: &[Laid], size: u64, align: u64, tag: u32) -> Option<CType> {
    if !words.crossing {
        return None;
    }
    let records = records
        .iter()
        .map(|record| record.c.clone())
        .collect::<Option<Vec<_>>>()?;
    Some(CType::Variant {
        records,
        size,
        align,
        tag: tag as u8,
    })
}

/// `value` rounded up to a multiple of `align`, above zero; none past
/// `2^64`.
fn round_up(value: u64, align: u64) -> Option<u64> {
    let left = value % align;
    if left == 0 {
        Some(value)
    } else {
        value.checked_add(align - left)
    }
}

/// The first constructor of a shape that has a field of `kind`, and the
/// place of that field.
fn shaped<K: PartialEq>(shapes: &[&[K]], kind: K) -> Option<(ConstructorNumber, u32)> {
    ConstructorNumber::each(shapes.len())
        .zip(shapes)
        .find_map(|(constructor, fields)| {
            let field = fields.iter().position(|each| *each == kind)?;
            Some((constructor, field as u32))
        })
}

impl<'s> Converting<'_, 's> {
    /// The member `layout` the block states it read (`Stating::Layout`),
    /// as the call of no type; none where the run plays no `layout`.
    ///
    /// # Errors
    ///
    /// `NoRule` where what is stated is no `layout`, `Unanswered` where
    /// the run plays `layout` and no member before the block does
    /// (`RowsInForce::member`), and the bound of the check.
    pub(crate) fn layout_member(&mut self) -> Result<Option<RigidNode>, Wrong> {
        let Some((_, value)) = self.stated_mention(luminus_terms::Stating::Layout, None)? else {
            return Ok(None);
        };
        Ok(self
            .weak_head(value)?
            .as_it_stands()
            .member_applied(self.machine.region())
            .map(|rigid| RigidNode::new(rigid.mention(), None)))
    }
}

/// How a value crosses to C.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum CType {
    /// `uintN_t` or `intN_t`, of its bytes.
    Number { bytes: u8, signed: bool },
    /// `unsigned char`.
    Byte,
    /// `float` or `double`, of its bytes.
    Float { bytes: u8 },
    /// A vector of `count` integers of `lane_bytes` each, as the C of
    /// the target passes one of its size: `uint32x4_t` on arm64,
    /// `__m128i` on x86-64.
    Vector {
        lane_bytes: u8,
        count: u64,
        signed: bool,
    },
    /// A pointer, to data or to a function, null or not.
    Address,
    /// `count` of an element in a row, which crosses only inside a struct.
    Array(Box<CType>, u64),
    /// A field at alignment 1, in a packed struct.
    Unaligned(Box<CType>),
    /// A struct of these fields, at the offsets their alignments give.
    Record(Vec<CType>),
    /// The C struct of the layout of a value of several constructors:
    /// the record of each, its bytes, its alignment and the bytes of its
    /// tag, none in the niche shape and with no tag.
    Variant {
        records: Vec<CType>,
        size: u64,
        align: u64,
        tag: u8,
    },
}

impl CType {
    /// Whether C promotes a value of it given after `...`: an integer
    /// narrower than an `int`, a `Byte` or a `float`; a struct, the C of
    /// a record, a tuple or a variant, is passed as it is
    /// (`language/compilation.md`, Declared functions).
    #[must_use]
    pub fn promoted(&self) -> bool {
        match self {
            Self::Number { bytes, .. } => *bytes < 4,
            Self::Byte => true,
            Self::Float { bytes } => *bytes == 4,
            Self::Address
            | Self::Vector { .. }
            | Self::Array(..)
            | Self::Unaligned(_)
            | Self::Record(_)
            | Self::Variant { .. } => false,
        }
    }

    /// Whether it holds, alone or at any depth of a struct, a vector of
    /// other than 8 or 16 bytes, which no target passes as it passes
    /// those: System V puts one of 32 bytes in memory without AVX and in
    /// registers with it, and AAPCS64 has short vectors of 8 and 16 bytes
    /// alone (`language/compilation.md`, Declared functions).
    #[must_use]
    pub fn holds_vector_that_does_not_cross(&self) -> bool {
        let mut work = vec![self];
        while let Some(c) = work.pop() {
            match c {
                Self::Vector {
                    lane_bytes, count, ..
                } => {
                    if !matches!(u64::from(*lane_bytes) * count, 8 | 16) {
                        return true;
                    }
                }
                Self::Array(element, _) | Self::Unaligned(element) => work.push(element),
                Self::Record(fields) => work.extend(fields),
                Self::Variant { records, .. } => work.extend(records),
                Self::Number { .. } | Self::Byte | Self::Float { .. } | Self::Address => {}
            }
        }
        false
    }
}

/// How the constructors of a `type` lie in memory at its arguments
/// (`Converting::constructors_laid`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum ConstructorsLaid {
    /// None can be built: a record of no field.
    Empty,
    /// One is laid out alone, as its record with no tag: the one
    /// constructor of the `type`, or the one of several that can be
    /// built, by its place.
    Alone(usize),
    /// Several can be built, which the indices tell apart at each
    /// instance: each record at offset 0, with no tag; whether each can
    /// be built, by its place.
    Untagged(Vec<bool>),
    /// Several can be built that may meet: a tag, in the tag shape or the
    /// niche shape.
    Tagged,
}

/// How a constructor whose building waits on a variable is read where
/// the constructors of a `type` are laid out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Waiting {
    /// It leaves the decision waiting.
    Waits,
    /// It may be built, as wherever the type is used: a judgment over
    /// every instance reads it so.
    MayBeBuilt,
}

/// The rules of this module, as the layers above reach them: each lends
/// the view and runs the rule of the same name on it. O(1) beside it.
impl<'s> crate::layer::ConversionLayer<'s> {
    #[inline]
    pub fn lays_out(&mut self, call: Value) -> Result<Option<bool>, Wrong> {
        self.view().lays_out(call)
    }

    #[inline]
    pub fn tag_bytes(&mut self, of: Value) -> Result<TagBytes, Wrong> {
        self.view().tag_bytes(of)
    }

    #[inline]
    pub fn lanes_counted(&mut self, type_: Value) -> Result<Option<Value>, Wrong> {
        self.view().lanes_counted(type_)
    }

    #[inline]
    pub fn lanes_of_count(&mut self, type_: Value, wanted: u64) -> Result<Option<Value>, Wrong> {
        self.view().lanes_of_count(type_, wanted)
    }
}
