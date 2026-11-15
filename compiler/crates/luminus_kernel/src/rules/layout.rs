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
//!   row: a byte, an address, an array, `Unaligned` and a float. A fixed
//!   integer of closed sign and width is a number of its bytes. At the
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
//! - It is stuck at a type variable, a sign or width not closed, a
//!   declared type the table does not hold, a field that is stuck, a size
//!   of `2^64` bytes or more, and a `type` that holds itself, or a `type`
//!   whose layout asks it, in a field not behind an address: the type of
//!   the field as declared is read for one (`holds_in_work`).
//!
//! The niche of a layout is the values one scalar in it cannot hold, at
//! its offset: an address cannot be zero, a tag past the last
//! constructor is none, and an unsigned field of a named `type` holds
//! none past the bounds its fields held at `ghost` state of it,
//! `natural(f) < c` and the like with `c` a numeral (`bound_of`). A record takes the niche of its field that
//! leaves out the most values, the first of equals.
//!
//! Time: O(the nodes of the layout), each a step of the check, and a
//! `type` laid out again at each record that holds it. Space: one value
//! for each node. The cell of the neutral of the call keeps the answer
//! within a check.

use luminus_structures::natural;
use luminus_terms::{Class, Declaration, Kind, Known, Operation, Table};

use crate::rules::built::Built;
use crate::rules::check::Check;
use crate::rules::class::Answer;
use crate::rules::crossing::CType;
use crate::rules::numbers::Numeric;
use crate::rules::run::{Part, Refusal, Run, Wrong};
use crate::rules::typing::Telescope;
use crate::rules::value::{Arguments, Elimination, Global, Head, Rigid, RigidNode, Value};

/// The constructors of `Layout`, by number.
mod shape {
    pub(super) const SCALAR: usize = 0;
    pub(super) const ARRAY: usize = 1;
    pub(super) const UNALIGNED: usize = 2;
    pub(super) const RECORD: usize = 3;
    pub(super) const FIELD: usize = 4;
    pub(super) const ERASED: usize = 5;
    pub(super) const END: usize = 6;
    pub(super) const TAGGED: usize = 7;
    pub(super) const UNTAGGED: usize = 8;
    pub(super) const CHOICE: usize = 9;
    pub(super) const LAST: usize = 10;
    pub(super) const NICHE: usize = 11;
}

/// The kinds of a scalar, by number, and the flag of a number.
mod scalar {
    pub(super) const NUMBER: usize = 0;
    pub(super) const BYTE: usize = 1;
    pub(super) const ADDRESS: usize = 2;
    pub(super) const CODE: usize = 3;
    pub(super) const SIGNED: usize = 0;
    pub(super) const UNSIGNED: usize = 1;
}

/// The two sides of a comparison.
type Sides<U> = (Value<U>, Value<U>);

/// The bytes of a word of the target.
const WORD: u64 = 8;

/// What a layout is written with: `layout` itself, `Layout`, the kind of
/// a scalar, its flag and the `Natural`, as values of the check.
#[derive(Clone, Copy)]
pub(crate) struct Words {
    call: RigidNode,
    layout: Rigid,
    kind: Rigid,
    flag: Rigid,
    natural: Rigid,
    /// Whether each layout found also gives its C reading
    /// (`crossing.rs`).
    pub(crate) crossing: bool,
}

/// What a layout stopped at, kept while `has_layout` asks (`copies.rs`):
/// each value it read that is not known, and whether a `type` held itself
/// in a field not behind an address.
pub(crate) struct Stuck<U> {
    pub(crate) at: Vec<Value<U>>,
    pub(crate) holds_itself: bool,
}

impl<U> Default for Stuck<U> {
    fn default() -> Self {
        Self {
            at: Vec::new(),
            holds_itself: false,
        }
    }
}

/// A layout found: its value, and what a record around it reads of it.
#[derive(Clone)]
pub(crate) struct Laid<U> {
    value: Value<U>,
    pub(crate) size: u64,
    align: u64,
    niche: Option<Niche>,
    /// How it crosses to C, where `Words::crossing` asked.
    pub(crate) c: Option<CType>,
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

impl<'s, R: Run<'s>> Check<'s, R> {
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
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let [run] = runs else {
            return Ok(None);
        };
        if run.count != 1 {
            return Ok(None);
        }
        let type_ = self.state.region.value(run.start).ok_or(Wrong::Malformed)?;
        let Some(words) = self.layout_words(member)? else {
            return Ok(None);
        };
        // An array and `Unaligned` hold the call at what they hold.
        if let Value::Rigid(rigid) = self.weak_head(type_)? {
            let node = self.state.region.rigids[rigid.0];
            let given = node.arguments.unwrap_or(Arguments::NONE);
            let table = match self.known_name(node.global()) {
                Some(Known::Former { table, .. }) => table,
                _ => None,
            };
            let argument = |check: &Self, at: u32| {
                check
                    .state
                    .region
                    .value(given.start + at)
                    .ok_or(Wrong::Malformed)
            };
            match (table, given.count) {
                (Some(Table::Array), 2) if !self.erased(type_)? => {
                    let element = self.layout_at(words, argument(self, 0)?)?;
                    let count = argument(self, 1)?;
                    return self
                        .laid_constructor(words, shape::ARRAY, &[element, count])
                        .map(Some);
                }
                (Some(Table::Unaligned), 1) if !self.erased(type_)? => {
                    let inner = self.layout_at(words, argument(self, 0)?)?;
                    return self
                        .laid_constructor(words, shape::UNALIGNED, &[inner])
                        .map(Some);
                }
                _ => {}
            }
        }
        let mut in_work = Vec::new();
        Ok(self
            .laid(words, type_, &mut in_work)?
            .map(|laid| laid.value))
    }

    /// Whether a type is known to be of class `ghost` or `tracked`.
    fn erased(&mut self, type_: Value<R::Unknown>) -> Result<bool, Wrong> {
        Ok(self.in_program(type_)? == Some(Answer::No))
    }

    /// Whether a value of a type is in the program; none where its class
    /// waits on an unknown, which a comparison that asked waits on.
    pub(crate) fn in_program(&mut self, type_: Value<R::Unknown>) -> Result<Option<Answer>, Wrong> {
        match self.class_of(type_) {
            Ok(class) => Ok(Some(class.in_program)),
            Err(Refusal::Stuck(unknown)) => {
                self.rule_waits.get_or_insert(unknown);
                Ok(None)
            }
            Err(Refusal::Wrong(wrong)) => Err(wrong),
        }
    }

    /// The call of `layout` at a type, as a value.
    fn layout_at(
        &mut self,
        words: Words,
        type_: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        let function = self.state.region.rigid(RigidNode {
            mention: words.call.mention,
            arguments: None,
        });
        let arguments = self.state.run_of(&[type_]);
        self.state
            .eliminate_value(&self.run, function, Elimination::Apply(arguments))
    }

    /// `Layout`, the kind of a scalar, its flag and the `Natural`, read
    /// off the type of `layout` and the fields of `.Scalar`, which
    /// `known.rs` checked.
    pub(crate) fn layout_words(&mut self, call: RigidNode) -> Result<Option<Words>, Wrong> {
        let declared = self.state.declared_type(&self.run, call.mention)?;
        let Value::FunctionType(closure) = self.weak_head(declared)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        self.bind(&mut telescope)?;
        let result = self.result(&telescope)?;
        let Value::Rigid(layout) = self.weak_head(result)? else {
            return Ok(None);
        };
        let [kind, natural] = self.field_formers(layout, shape::SCALAR, [0, 1])?;
        let (Some(kind), Some(natural)) = (kind, natural) else {
            return Ok(None);
        };
        let [flag, _] = self.field_formers(kind, scalar::NUMBER, [0, 0])?;
        let Some(flag) = flag else {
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

    /// The formers at the head of two fields of a constructor of a
    /// `type` of no binder.
    fn field_formers(
        &mut self,
        former: Rigid,
        constructor: usize,
        positions: [u32; 2],
    ) -> Result<[Option<Rigid>; 2], Wrong> {
        let node = self.state.region.rigids[former.0];
        let mentions = self.state.constructor_mentions(&self.run, node.mention);
        let mention = *mentions.get(constructor).ok_or(Wrong::Malformed)?;
        let (Some(mut telescope), _) = self.fields_of(node, mention)? else {
            return Ok([None, None]);
        };
        let mut found = [None, None];
        let mut position = 0;
        while telescope.given() < telescope.count() {
            let type_ = self.parameter(&telescope)?;
            for (at, wanted) in positions.iter().enumerate() {
                if *wanted == position
                    && let Value::Rigid(rigid) = self.weak_head(type_)?
                {
                    found[at] = Some(rigid);
                }
            }
            self.bind(&mut telescope)?;
            position += 1;
        }
        Ok(found)
    }

    /// A constructor of `Layout` at these fields.
    fn laid_constructor(
        &mut self,
        words: Words,
        number: usize,
        fields: &[Value<R::Unknown>],
    ) -> Result<Value<R::Unknown>, Wrong> {
        let arguments = self.state.run_of(fields);
        self.state
            .constructed(&self.run, words.layout, number, arguments)
    }

    /// A closed `Natural` of this value.
    fn laid_number(&mut self, words: Words, number: u128) -> Value<R::Unknown> {
        let low = number as u64;
        let high = (number >> 64) as u64;
        let mut digits = natural::from_word(low);
        if high != 0 {
            digits = natural::sum(
                &digits,
                &natural::shifted_left(&natural::from_word(high), 64),
            );
        }
        self.state.number(words.natural, &digits)
    }

    /// `.Scalar(kind, size, size)`.
    fn laid_scalar(
        &mut self,
        words: Words,
        kind: usize,
        signed: Option<bool>,
        size: u64,
        niche: Option<Niche>,
        c: CType,
    ) -> Result<Laid<R::Unknown>, Wrong> {
        let kind = match signed {
            Some(signed) => {
                let flag = if signed {
                    scalar::SIGNED
                } else {
                    scalar::UNSIGNED
                };
                let flag = self
                    .state
                    .constructed(&self.run, words.flag, flag, Arguments::NONE)?;
                let fields = self.state.run_of(&[flag]);
                self.state
                    .constructed(&self.run, words.kind, kind, fields)?
            }
            None => self
                .state
                .constructed(&self.run, words.kind, kind, Arguments::NONE)?,
        };
        let bytes = self.laid_number(words, u128::from(size));
        let value = self.laid_constructor(words, shape::SCALAR, &[kind, bytes, bytes])?;
        Ok(Laid {
            value,
            size,
            align: size,
            niche,
            c: words.crossing.then_some(c),
        })
    }

    /// The layout of a record of no byte: what a type of class `ghost` or
    /// `tracked` is, with its one link `.Erased(.End)` or none.
    fn laid_empty(&mut self, words: Words, erased: bool) -> Result<Laid<R::Unknown>, Wrong> {
        let mut fields = self.laid_constructor(words, shape::END, &[])?;
        if erased {
            fields = self.laid_constructor(words, shape::ERASED, &[fields])?;
        }
        let zero = self.laid_number(words, 0);
        let one = self.laid_number(words, 1);
        let value = self.laid_constructor(words, shape::RECORD, &[fields, zero, one])?;
        Ok(Laid {
            value,
            size: 0,
            align: 1,
            niche: None,
            c: words.crossing.then(|| CType::Record(Vec::new())),
        })
    }

    /// The layout of a type, with its size, alignment and niche; none
    /// where it is stuck. `in_work` holds the `type`s whose layout asks
    /// this one.
    pub(crate) fn laid(
        &mut self,
        words: Words,
        type_: Value<R::Unknown>,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Laid<R::Unknown>>, Wrong> {
        self.nested(|check| check.laid_here(words, type_, in_work))
    }

    fn laid_here(
        &mut self,
        words: Words,
        type_: Value<R::Unknown>,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Laid<R::Unknown>>, Wrong> {
        self.state.step()?;
        let type_ = self.weak_head(type_)?;
        if matches!(type_, Value::Sort(..)) {
            return self.laid_empty(words, true).map(Some);
        }
        match self.in_program(type_)? {
            None | Some(Answer::Maybe) => return Ok(self.stuck_on(type_)),
            Some(Answer::No) => return self.laid_empty(words, true).map(Some),
            Some(Answer::Yes) => {}
        }
        match type_ {
            Value::FunctionType(closure) => {
                let telescope = self.telescope_of(closure)?;
                // A kind not stated is read off the function type.
                match self.telescope_kind(&telescope) {
                    Ok(Kind::Runs) => self
                        .laid_scalar(words, scalar::CODE, None, WORD, None, CType::Address)
                        .map(Some),
                    Ok(_) => Ok(None),
                    Err(Refusal::Stuck(unknown)) => {
                        self.rule_waits.get_or_insert(unknown);
                        Ok(None)
                    }
                    Err(Refusal::Wrong(wrong)) => Err(wrong),
                }
            }
            Value::TupleType(closure) => {
                let telescope = self.telescope_of(closure)?;
                self.laid_record(words, telescope, None, in_work)
            }
            Value::Rigid(rigid) => self.laid_former(words, type_, rigid, in_work),
            _ => Ok(self.stuck_on(type_)),
        }
    }

    /// A layout stopped at a value that is not known: kept for whoever
    /// asks what it waits on (`copies.rs`, `has_layout`).
    fn stuck_on(&mut self, value: Value<R::Unknown>) -> Option<Laid<R::Unknown>> {
        if let Some(stuck) = &mut self.layout_stuck {
            stuck.at.push(value);
        }
        None
    }

    /// The layout of a former applied to its arguments.
    fn laid_former(
        &mut self,
        words: Words,
        type_: Value<R::Unknown>,
        rigid: Rigid,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Laid<R::Unknown>>, Wrong> {
        let node = self.state.region.rigids[rigid.0];
        let global = node.global();
        let given = node.arguments.unwrap_or(Arguments::NONE);
        let argument = |check: &Self, at: u32| {
            check
                .state
                .region
                .value(given.start + at)
                .ok_or(Wrong::Malformed)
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
                        self.laid_scalar(words, scalar::NUMBER, Some(signed), bytes, None, c)
                            .map(Some)
                    }
                    Err(Refusal::Stuck(unknown)) => {
                        self.rule_waits.get_or_insert(unknown);
                        Ok(None)
                    }
                    Err(Refusal::Wrong(wrong)) => Err(wrong),
                    Ok(_) => Ok(self.stuck_on(type_)),
                };
            }
            Some(Known::Former { table, .. }) => {
                let Some(table) = table else {
                    return Ok(None);
                };
                return match (table, given.count) {
                    (Table::Byte, 0) => self
                        .laid_scalar(words, scalar::BYTE, None, 1, None, CType::Byte)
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
                            scalar::ADDRESS,
                            None,
                            WORD,
                            Some(niche),
                            CType::Address,
                        )
                        .map(Some)
                    }
                    (Table::Array, 2) => {
                        let count = argument(self, 1)?;
                        let Some((false, magnitude)) = self.closed_integer(count)? else {
                            return Ok(self.stuck_on(count));
                        };
                        let Some(count_word) = natural::to_word(&magnitude) else {
                            return Ok(None);
                        };
                        let Some(element) = self.laid(words, argument(self, 0)?, in_work)? else {
                            return Ok(None);
                        };
                        let Some(size) = element.size.checked_mul(count_word) else {
                            return Ok(None);
                        };
                        let value =
                            self.laid_constructor(words, shape::ARRAY, &[element.value, count])?;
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
                        let Some(inner) = self.laid(words, argument(self, 0)?, in_work)? else {
                            return Ok(None);
                        };
                        let value =
                            self.laid_constructor(words, shape::UNALIGNED, &[inner.value])?;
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
                        let bytes = match self.state.constructor_of(&self.run, precision)? {
                            Some((_, 0)) => 4,
                            Some((_, 1)) => 8,
                            _ => return Ok(self.stuck_on(precision)),
                        };
                        let c = CType::Float { bytes: bytes as u8 };
                        self.laid_scalar(words, scalar::NUMBER, Some(false), bytes, None, c)
                            .map(Some)
                    }
                    _ => Ok(None),
                };
            }
            _ => {}
        }
        if !matches!(
            self.state.declaration(&self.run, global, Part::Kind),
            Some(Declaration::Former { .. })
        ) {
            // A declared type the table does not hold.
            return Ok(None);
        }
        in_work.push(global);
        let laid = self.laid_type(words, node, in_work);
        in_work.pop();
        laid
    }

    /// The layout of a `type` at its arguments.
    fn laid_type(
        &mut self,
        words: Words,
        node: RigidNode,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Laid<R::Unknown>>, Wrong> {
        let global = node.global();
        let constructors = self.state.constructor_mentions(&self.run, node.mention);
        let declared = self.declared_former(global)?;
        match constructors[..] {
            [] => return self.laid_empty(words, false).map(Some),
            [_] => return self.laid_constructor_record(words, node, declared, 0, in_work),
            _ => {}
        }
        let built = match self.constructors_built(node) {
            Ok(built) => built,
            Err(Refusal::Stuck(unknown)) => {
                self.rule_waits.get_or_insert(unknown);
                return Ok(None);
            }
            Err(Refusal::Wrong(wrong)) => return Err(wrong),
        };
        let count = |which: Built| built.iter().filter(|&&each| each == which).count();
        // Whether some layout holds wherever the type is used asks no
        // decision of what waits: a constructor whose building waits on a
        // variable may be built there, and is laid out (`copies.rs`,
        // `has_layout`).
        let (yes, waits) = match self.layout_stuck {
            Some(_) => (count(Built::Yes) + count(Built::Waits), 0),
            None => (count(Built::Yes), count(Built::Waits)),
        };
        match (yes, waits) {
            (0, 0) => return self.laid_empty(words, false).map(Some),
            (1, 0) => {
                let alone = built.iter().position(|&each| each != Built::Never);
                let alone = alone.ok_or(Wrong::Malformed)?;
                return self.laid_constructor_record(words, node, declared, alone, in_work);
            }
            (2.., _) => {}
            _ => {
                if self.layout_stuck.is_some() {
                    let type_ = self.state.region.rigid(node);
                    self.stuck_on(type_);
                }
                return Ok(None);
            }
        }
        let mut records = Vec::with_capacity(constructors.len());
        for number in 0..constructors.len() {
            match self.laid_constructor_record(words, node, declared, number, in_work)? {
                Some(record) => records.push(record),
                None => return Ok(None),
            }
        }
        let needs_tag = match self.needs_tag(global) {
            Ok(needs) => needs,
            Err(Refusal::Stuck(unknown)) => {
                self.rule_waits.get_or_insert(unknown);
                return Ok(None);
            }
            Err(Refusal::Wrong(wrong)) => return Err(wrong),
        };
        let tag = match self.state.declaration(&self.run, global, Part::Kind) {
            Some(Declaration::Former { tag, .. }) => tag,
            _ => None,
        };
        self.laid_choices(words, &records, needs_tag, tag)
    }

    /// The records of several constructors: with no tag, in the niche
    /// shape, or in the tag shape.
    fn laid_choices(
        &mut self,
        words: Words,
        records: &[Laid<R::Unknown>],
        needs_tag: bool,
        stated: Option<u8>,
    ) -> Result<Option<Laid<R::Unknown>>, Wrong> {
        let align = records.iter().map(|record| record.align).max().unwrap_or(1);
        let largest = records.iter().map(|record| record.size).max().unwrap_or(0);
        let mut chain =
            self.laid_constructor(words, shape::LAST, &[records[records.len() - 1].value])?;
        for record in records[..records.len() - 1].iter().rev() {
            chain = self.laid_constructor(words, shape::CHOICE, &[record.value, chain])?;
        }
        if !needs_tag {
            let Some(size) = round_up(largest, align) else {
                return Ok(None);
            };
            let fields = [
                chain,
                self.laid_number(words, u128::from(size)),
                self.laid_number(words, u128::from(align)),
            ];
            let value = self.laid_constructor(words, shape::UNTAGGED, &fields)?;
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
            let fields = [
                chain,
                self.laid_number(words, held as u128),
                self.laid_number(words, u128::from(niche.offset)),
                self.laid_number(words, u128::from(niche.width)),
                self.laid_number(words, low),
                self.laid_number(words, u128::from(size)),
                self.laid_number(words, u128::from(align)),
            ];
            let value = self.laid_constructor(words, shape::NICHE, &fields)?;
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
            (Some(bytes), _) if last >> (8 * u32::from(bytes)).min(127) != 0 => return Ok(None),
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
        let fields = [
            chain,
            self.laid_number(words, u128::from(tag)),
            self.laid_number(words, u128::from(start)),
            self.laid_number(words, u128::from(size)),
            self.laid_number(words, u128::from(align)),
        ];
        let value = self.laid_constructor(words, shape::TAGGED, &fields)?;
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
    fn holds_in_work(
        &mut self,
        type_: Value<R::Unknown>,
        in_work: &[Global],
    ) -> Result<bool, Wrong> {
        let mut work = vec![type_];
        while let Some(at) = work.pop() {
            self.state.step()?;
            match self.weak_head(at)? {
                Value::Rigid(rigid) => {
                    let node = self.state.region.rigids[rigid.0];
                    let global = node.global();
                    if in_work
                        .iter()
                        .any(|&outer| self.state.same_global(outer, global))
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
                    let given = node.arguments.unwrap_or(Arguments::NONE);
                    for position in 0..given.count {
                        work.push(
                            self.state
                                .region
                                .value(given.start + position)
                                .ok_or(Wrong::Malformed)?,
                        );
                    }
                }
                Value::TupleType(closure) => {
                    let mut telescope = self.telescope_of(closure)?;
                    while telescope.given() < telescope.count() {
                        work.push(self.parameter(&telescope)?);
                        self.bind(&mut telescope)?;
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// The bound a proposition puts on one of `variables`, an unsigned
    /// field: `NaturalLessOrEqual`, or a definition that is one step from
    /// it as `NaturalLess` is, of `natural` of the field and a numeral,
    /// either way round. The field and the lowest and highest values it
    /// leaves; none for any other proposition.
    fn bound_of(
        &mut self,
        proposition: Value<R::Unknown>,
        variables: &[Value<R::Unknown>],
    ) -> Result<Option<(usize, u128, u128)>, Wrong> {
        let Some((left, right)) = self.natural_less_or_equal(proposition, true)? else {
            return Ok(None);
        };
        // The number of a field, with as many successors over it.
        let read =
            |check: &mut Self, side: Value<R::Unknown>| -> Result<Option<(usize, u128)>, Wrong> {
                let mut side = check.state.force(&check.run, side)?;
                let mut above = 0;
                loop {
                    for (field, &variable) in variables.iter().enumerate() {
                        if check.reads_number_of(side, variable)? {
                            return Ok(Some((field, above)));
                        }
                    }
                    match check.state.taken(&check.run, side)? {
                        Some((1, arguments)) if arguments.count == 1 && above == 0 => {
                            let below = check.state.region.value(arguments.start);
                            side = check
                                .state
                                .force(&check.run, below.ok_or(Wrong::Malformed)?)?;
                            above = 1;
                        }
                        _ => return Ok(None),
                    }
                }
            };
        let closed = |check: &mut Self, side: Value<R::Unknown>| -> Result<Option<u128>, Wrong> {
            Ok(match check.closed_integer(side)? {
                Some((false, magnitude)) if natural::bits(&magnitude) <= 64 => {
                    natural::to_word(&magnitude).map(u128::from)
                }
                _ => None,
            })
        };
        if let (Some((field, above)), Some(numeral)) = (read(self, left)?, closed(self, right)?) {
            return Ok(numeral
                .checked_sub(above)
                .map(|highest| (field, 0, highest)));
        }
        if let (Some(numeral), Some((field, 0))) = (closed(self, left)?, read(self, right)?) {
            return Ok(Some((field, numeral, u128::MAX)));
        }
        Ok(None)
    }

    /// The two sides of a call of the `Natural`'s `LessOrEqual` that a
    /// value is, or, where `again`, that a definition it calls is after
    /// one step.
    fn natural_less_or_equal(
        &mut self,
        value: Value<R::Unknown>,
        again: bool,
    ) -> Result<Option<Sides<R::Unknown>>, Wrong> {
        let Value::Neutral(neutral) = self.state.force(&self.run, value)? else {
            return Ok(None);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (Head::Definition(mention), Some(of), Some(Elimination::Apply(arguments))) =
            (node.head, node.of, node.elimination)
        else {
            return Ok(None);
        };
        let below = self.state.region.neutrals[of.0];
        if below.of.is_some() || below.elimination.is_some() || arguments.count != 2 {
            return Ok(None);
        }
        if matches!(
            self.operation_of(mention.global())?,
            Some((Operation::LessOrEqual { .. }, Some(Known::Natural)))
        ) {
            let side = |check: &Self, at: u32| {
                check
                    .state
                    .region
                    .value(arguments.start + at)
                    .ok_or(Wrong::Malformed)
            };
            return Ok(Some((side(self, 0)?, side(self, 1)?)));
        }
        if !again {
            return Ok(None);
        }
        match self.state.unfolded(&self.run, neutral)? {
            Some(opened) => self.natural_less_or_equal(opened, false),
            None => Ok(None),
        }
    }

    /// The `type` of a former with each binder of its type a variable:
    /// its fields read as they are declared.
    fn declared_former(&mut self, global: Global) -> Result<RigidNode, Wrong> {
        let mention = self.state.by_rule(global)?;
        let declared = self.state.declared_type(&self.run, mention)?;
        let arguments = match self.weak_head(declared)? {
            Value::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    self.bind(&mut telescope)?;
                }
                Some(self.given(&telescope))
            }
            _ => None,
        };
        Ok(RigidNode { mention, arguments })
    }

    /// The record of constructor `number` of a `type` at its arguments,
    /// its fields erased as the `type` declares them.
    fn laid_constructor_record(
        &mut self,
        words: Words,
        node: RigidNode,
        declared: RigidNode,
        number: usize,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Laid<R::Unknown>>, Wrong> {
        let constructors = self.state.constructor_mentions(&self.run, node.mention);
        let constructor = *constructors.get(number).ok_or(Wrong::Malformed)?;
        let (Some(telescope), _) = self.fields_of(node, constructor)? else {
            return self.laid_empty(words, false).map(Some);
        };
        let generic = self.state.constructor_mentions(&self.run, declared.mention);
        let generic = *generic.get(number).ok_or(Wrong::Malformed)?;
        let (declared, _) = self.fields_of(declared, generic)?;
        self.laid_record(words, telescope, declared, in_work)
    }

    /// The record of the fields of a telescope, each erased where it is
    /// held at `ghost` or `tracked` or where its type is of such a class
    /// in `declared`, the same fields as the `type` declares them.
    fn laid_record(
        &mut self,
        words: Words,
        mut telescope: Telescope,
        mut declared: Option<Telescope>,
        in_work: &mut Vec<Global>,
    ) -> Result<Option<Laid<R::Unknown>>, Wrong> {
        let mut fields: Vec<Option<Laid<R::Unknown>>> = Vec::new();
        // The fields as declared, the types of those with no byte, and
        // the width of each unsigned integer, for the niches of bounds.
        let mut variables = Vec::new();
        let mut proofs = Vec::new();
        let mut unsigned = Vec::new();
        while telescope.given() < telescope.count() {
            let binder = self.next_binder(&telescope)?;
            let type_ = self.parameter(&telescope)?;
            let class_type = match declared {
                Some(declared) => self.parameter(&declared)?,
                None => type_,
            };
            if declared.is_some() && self.holds_in_work(class_type, in_work)? {
                if let Some(stuck) = &mut self.layout_stuck {
                    stuck.holds_itself = true;
                }
                return Ok(None);
            }
            let held_erased = matches!(binder.mark, Some(Class::Ghost | Class::Tracked));
            let erased = held_erased
                || match self.in_program(class_type)? {
                    Some(Answer::No) => true,
                    Some(_) => false,
                    None => return Ok(None),
                };
            if erased {
                fields.push(None);
                proofs.push(class_type);
                unsigned.push(None);
            } else {
                match self.laid(words, type_, in_work)? {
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
            self.bind(&mut telescope)?;
            if let Some(declared) = declared.as_mut() {
                variables.push(self.bind(declared)?);
            }
        }
        // A field of a named `type` held at `ghost` that bounds an
        // unsigned field by a numeral leaves out the values past it.
        let mut ranges: Vec<Option<(u128, u128)>> = unsigned
            .iter()
            .map(|width| width.map(|width: u32| (0, (1u128 << (8 * width)) - 1)))
            .collect();
        if declared.is_some() {
            for proof in proofs {
                if let Some((field, low, high)) = self.bound_of(proof, &variables)?
                    && let Some((lowest, highest)) = ranges[field].as_mut()
                {
                    *lowest = (*lowest).max(low);
                    *highest = (*highest).min(high);
                }
            }
        }
        for ((field, range), width) in fields.iter_mut().zip(ranges).zip(&unsigned) {
            if let (Some(field), Some((low, high)), Some(width)) = (field.as_mut(), range, width)
                && low <= high
                && (low, high) != (0, (1u128 << (8 * width)) - 1)
            {
                field.niche = Some(Niche {
                    offset: 0,
                    width: *width,
                    low,
                    high,
                });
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
        let mut chain = self.laid_constructor(words, shape::END, &[])?;
        for (field, at) in fields.iter().zip(&offsets).rev() {
            chain = match field {
                Some(field) => {
                    let at = self.laid_number(words, u128::from(*at));
                    self.laid_constructor(words, shape::FIELD, &[at, field.value, chain])?
                }
                None => self.laid_constructor(words, shape::ERASED, &[chain])?,
            };
        }
        let size_value = self.laid_number(words, u128::from(size));
        let align_value = self.laid_number(words, u128::from(align));
        let value =
            self.laid_constructor(words, shape::RECORD, &[chain, size_value, align_value])?;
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
fn variant<U>(words: Words, records: &[Laid<U>], size: u64, align: u64, tag: u32) -> Option<CType> {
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
