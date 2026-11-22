//! `layout(T)`: the layout of a type as data (`language/memory.md`,
//! Layout; `language/compilation.md`, Layout), and whether a value of a
//! type is held in the program, which the cells of a frame read.
//!
//! **A question.** The layout of a type inside a record is a question,
//! `Laying`: the type, where it is read, and the member stated `layout`
//! whose `Layout` it is written with. Its rule lays out one level of the
//! type and asks what that level needs: the class of the type and of each
//! field (`features/properties`), whether each field of each constructor
//! can be built (rule 5 of Rules), and the layout of each field, itself a
//! question. So a type is laid out once where it is read, whatever holds
//! it. Each layout asked through a field of a `type` keeps the `type`s
//! around it (`Inside`): a field that, as its `type` declares it, holds
//! one of them not behind an address holds itself by value and is stuck,
//! as is a question that asks itself. The rule asks each answer where
//! the level reads it, and goes on with it: a computation of a step that
//! reads an answer not given yet waits there, and is taken up once it is
//! given (`waiting.rs`, `head_answered`, `driven`).
//!
//! **The call.** `layout` is a declared function the block states
//! (`Known::Layout`); a call of it at a type is computed where a head is
//! read (`number_values.rs`, `computed`): to the answer of `Laying`. It
//! stays as it is where the answer is stuck, and stops the computation
//! where its rule holds no reply to it yet. At the call itself, `Array(T, n)` is
//! `.Array(layout(T), n)` and `Unaligned(T)` is `.Unaligned(layout(T))`
//! whatever `T` and `n` are, where the type is in the program; inside a
//! record the element is laid out, since its size gives the offsets.
//! `size` and `align` are definitions of the library over that value, so
//! they compute with it, and are atoms of decided arithmetic where it
//! waits.
//!
//! **The rows.** A sort, and a type whose values are not in the program,
//! is `.Record(.Erased(.End), 0, 1)`; a function type that runs is
//! `.Scalar(.Code, 8, 8)`; a former of the backend's table is its row,
//! and an integer of closed sign and width a number of its bytes. A tuple
//! type and a `type` of one constructor are a record: each field with
//! bytes at the next offset its alignment divides, the size rounded up to
//! the largest alignment; a field is erased where it is held at `ghost`
//! or `tracked`, or where its type is not in the program at the
//! parameters of its `type` as declared. A `type` of no constructor is
//! `.Record(.End, 0, 1)`.
//!
//! **Several constructors.** Each constructor at the arguments is built
//! or never built, as rule 5 answers it of its fields (the property
//! `Built`). None built is the record of no field; one built is its
//! record alone; two built are every record: at offset 0 with no tag where no two constructors meet
//! (`language/proofs.md`, No size), in the niche shape where every record
//! but one has no byte, that one's niche leaves out a value for each
//! other and the `type` states no `#[tag(W)]`, and in the tag shape
//! otherwise.
//!
//! **Niches.** The niche of a layout is the run of values one scalar in it
//! holds, at its offset: an address is not zero, a tag holds the
//! constructors, and an unsigned field of a record holds what the facts
//! of its erased fields leave, each read by decided arithmetic
//! (`reading.rs`) or, `f == c` and `f != c` at the field's own type with
//! a closed `c`, by the comparison; a fact of two fields bounds neither.
//! The values left are a range less some points, and the niche is the
//! least range that may wrap and holds them, which leaves out the longest
//! run of the others, the lowest of equals. A record takes the niche of
//! its field that leaves out the most, the first of equals.
//!
//! It is stuck at a type variable, a sign or width not closed, a count of
//! an array inside a record that is not closed, a declared type the table
//! does not hold, a size of `2^64` bytes or more, a field that is stuck,
//! and a `type` asked inside its own layout.
//!
//! **Held in the program** (`language/theory.md`, The class), read off
//! the type as applied, for the cells of a frame (`cells.rs`): a declared
//! former or a `type` by the class its sort is marked with; a `type` of
//! no mark in the program where a field of it is, at its arguments, a
//! token where a field is one, `ghost` otherwise, and `ghost` where it is
//! met again inside its own reading; a tuple type by its fields; a
//! function type in the program where it runs; a sort `ghost`; anything
//! that waits by the class of its sort, `Type` counting as in the
//! program. A `type` with a token field and several constructors may need
//! a tag, and is not read here.
//!
//! Time: for each type laid out, one level: its fields, each read once,
//! and for several constructors one unification of the indices for each
//! pair (`needs_tag`); the facts of a record with an unsigned field read
//! once each, and the run left out found in O(k log k) for `k` values put
//! out. Space: one value for each node, and one answer for each type.

use luminus_rules::Root;
use luminus_rules::{Array, Feature, Question, Refusal, Value as _, ValueId, indices, rule};

use crate::features::properties::Answered;
use luminus_rules::{Chain, FrozenArray, InRun, Spent, waits};
use luminus_structures::{Handle, Integer, Interned, natural};
use luminus_terms::{Class, Declaration, Kind, Known, Member, Table};

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::Property;
use crate::features::properties::class::{Answer, TypeClass};
use crate::member_facts::declaration_of;
use crate::number_values::NumberType;
use crate::reading::Hole;
use crate::values::{Closure, Elimination, Global, Head, Instance, Node, ReadUnder, Spine, Value};
use crate::waiting::{Budget, Wanted, answer_of, driven, head_answered};
use crate::world::{Asked, Wrong};

/// The bytes of a word of the target.
const WORD: u64 = 8;

pub struct Layouts;
impl Feature for Layouts {}

/// How the values of a type are held: in the program, as a token, or not
/// at all (`ghost`, a proposition, a sort).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Held {
    Program,
    Token,
    Ghost,
}

/// Why a layout is not found: it is stuck.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Stuck;

/// The layout of a type inside a record, asked: the type where it is
/// read, and the member stated `layout` under its instance.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct LayoutAsked {
    call: (Global, Instance),
    inside: Inside,
    read: ReadUnder<Value>,
}

/// The `type`s whose layout asks this one, each through a field that
/// holds it by value: met again, it holds itself and has no size.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Inside(Option<Handle<Box<[Global]>>>);

impl Inside {
    pub(crate) const NONE: Inside = Inside(None);
}

/// The question of a layout.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Laying(Handle<LayoutAsked>);

/// The answer of a layout: a layout found, or none where it is stuck.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LaidOut(Option<Handle<Laid>>);

impl LaidOut {
    /// The answer of a layout that is stuck.
    pub(crate) const STUCK: LaidOut = LaidOut(None);
}

impl luminus_rules::Value for Laying {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Laying {
        Laying(Handle::of(id))
    }
}

impl luminus_rules::Value for LaidOut {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> LaidOut {
        LaidOut(Option::of(id))
    }
}

impl Question for Laying {
    type Answer = LaidOut;
    type Owner = Layouts;
    fn join(self, first: LaidOut, second: LaidOut) -> Option<LaidOut> {
        (first == second).then_some(first)
    }
}

/// A layout found: its value, its size and alignment, and its niche.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Laid {
    value: Value,
    size: u64,
    align: u64,
    niche: Option<Niche>,
}

/// The values a scalar of `width` bytes at `offset` holds: from `low` to
/// `high`, around the end where `high` is below `low`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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

/// The values the facts among the fields of a record leave an unsigned
/// field of `width` bytes: those from `lowest` to `highest`, but those
/// in `out`.
#[derive(Clone, Debug)]
struct LeftValues {
    width: u32,
    lowest: i128,
    highest: i128,
    out: Vec<i128>,
}

impl LeftValues {
    /// Every value of the width.
    fn all(width: u32) -> LeftValues {
        LeftValues {
            width,
            lowest: 0,
            highest: (1i128 << (8 * width)) - 1,
            out: Vec::new(),
        }
    }

    /// The least range, around the end where it must, that holds every
    /// value left: it leaves out the longest run of values left out, the
    /// one that starts lowest of equals. None where every value is left,
    /// or none is.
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
        // Each run, (start, length).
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

/// The tables of the layouts asked and found.
pub(crate) struct Tables {
    asked: Interned<LayoutAsked>,
    laid: Interned<Laid>,
    inside: Interned<Box<[Global]>>,
}

impl Tables {
    pub(crate) fn new() -> Tables {
        Tables {
            asked: Interned::new(),
            laid: Interned::new(),
            inside: Interned::new(),
        }
    }
}

/// What a layout is written with: the member stated `layout`, the
/// constructors of `Layout` and of the kind of a scalar, the flag of a
/// number and the `Natural`.
#[derive(Clone, Copy, Debug)]
struct Words<'a> {
    call: (Global, Instance),
    inside: Inside,
    layout: (Global, Instance, &'a [Member]),
    kind: (Global, Instance, &'a [Member]),
    flag: (Global, Instance, &'a [Member]),
    natural: Global,
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// The words of the layout of `call`, from the formers `layout_words`
    /// found, each with its constructors.
    fn words(
        self,
        call: (Global, Instance),
        inside: Inside,
        (formers, natural): ([(Global, Instance); 3], Global),
    ) -> Words<'w> {
        let with_constructors = |(global, instance): (Global, Instance)| {
            let constructors = self.world.source(global.source).constructors(global.member);
            (global, instance, constructors)
        };
        Words {
            call,
            inside,
            layout: with_constructors(formers[0]),
            kind: with_constructors(formers[1]),
            flag: with_constructors(formers[2]),
            natural,
        }
    }
}

/// The constructors of `Layout` this module builds and reads, in the
/// order `language/memory.md`, Layout, declares them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum LayoutLink {
    Scalar,
    Array,
    Unaligned,
    Record,
    Field,
    Erased,
    End,
    Tagged,
    Untagged,
    Choice,
    Last,
    Niche,
}

/// The constructors of the kind of a scalar, in the order they are
/// declared.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ScalarKind {
    Number,
    Byte,
    Address,
    Code,
}

pub(crate) type Found = Result<Laid, Stuck>;

/// The layout of the type `question` asks, one level: each answer the
/// level reads is asked where it reads it, and the level goes on with it.
#[rule]
pub(crate) fn laid_out<'w, 'b>(question: Laying, world: &'w World<'b>) -> Result<LaidOut, Refusal> {
    let asked = *world.layouts.asked.get(question.0);
    let laid = level(asked, world).await?;
    Ok(LaidOut(
        laid.ok().map(|laid| world.layouts.laid.intern(laid)),
    ))
}

/// The layout of the type `read` reads, inside a record, as its question
/// answers it: the type's weak head read, then its question asked.
#[rule]
pub(crate) fn layout_answered<'w, 'b>(
    at: Option<Asked>,
    budget: Budget,
    (call, inside, read): ((Global, Instance), Inside, ReadUnder<Value>),
    world: &'w World<'b>,
) -> Result<(Budget, Result<Found, Wrong>), Refusal> {
    let (budget, type_) = head_answered(at, budget, read, world).await?;
    let type_ = match type_ {
        Ok(type_) => type_,
        Err(wrong) => return Ok((budget, Err(wrong))),
    };
    let laying = Reader::of(world, read).laying(call, inside, type_);
    let answer = answer_of(at, Wanted::Layout(laying), world).await?;
    Ok((budget, Ok(world.laid(answer))))
}

/// One level of the layout `asked` asks.
#[rule]
fn level<'w, 'b>(asked: LayoutAsked, world: &'w World<'b>) -> Result<Found, Refusal> {
    let fault = move |wrong| world.block_fault(None, wrong);
    let reader = Reader::of(world, asked.read);
    let call = asked.call;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(reader.in_run(region).layout_words(call))
    };
    let (budget, words) = driven(None, Budget::new(), step, world).await?;
    let Some(found) = words.map_err(fault)? else {
        return Ok(Err(Stuck));
    };
    let words = reader.words(call, asked.inside, found);
    let (budget, type_) = head_answered(None, budget, asked.read, world).await?;
    let type_ = type_.map_err(fault)?;
    let store = &world.store;
    if let Node::Sort { .. } = store.node(type_) {
        return Ok(Ok(reader.empty(words, true)));
    }
    let class = world.property(Property::Class, type_, reader.context, reader.clock);
    let class =
        TypeClass::of_word(Answered::of(answer_of(None, Wanted::Property(class), world).await?).0);
    match class.in_program {
        Answer::No => return Ok(Ok(reader.empty(words, true))),
        Answer::Maybe => return Ok(Err(Stuck)),
        Answer::Yes => {}
    }
    let laid = match store.node(type_) {
        Node::FunctionType {
            kind: Kind::Runs, ..
        } => {
            return Ok(Ok(reader.scalar(
                words,
                ScalarKind::Code as usize,
                None,
                WORD,
                None,
            )));
        }
        Node::TupleType(closure) => {
            record(reader, budget, words, closure, (Array::new(), None), world).await?
        }
        _ => {
            let applied = reader.applied(type_).map(|(global, instance, arguments)| {
                (global, instance, Array::of(arguments, world))
            });
            match applied {
                Some((global, instance, arguments)) => {
                    former(reader, budget, words, (global, instance), arguments, world).await?
                }
                None => return Ok(Err(Stuck)),
            }
        }
    };
    Ok(laid.1)
}

/// The layout of a former applied to its arguments.
#[rule]
fn former<'w, 'b>(
    reader: Reader<'w, 'b, ()>,
    budget: Budget,
    words: Words<'w>,
    (global, instance): (Global, Instance),
    arguments: Array<Value>,
    world: &'w World<'b>,
) -> Result<(Budget, Found), Refusal> {
    let fault = move |wrong| world.block_fault(None, wrong);
    match reader.known(global) {
        Some(Known::FixedInteger { .. }) => {
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(reader.in_run(region).fixed_integer(
                    words,
                    (global, instance),
                    arguments.read(world),
                ))
            };
            let (budget, laid) = driven(None, budget, step, world).await?;
            return Ok((budget, laid.map_err(fault)?));
        }
        Some(Known::Former { table, .. }) => {
            return table_row(reader, budget, words, table, arguments, world).await;
        }
        _ => {}
    }
    let Ok(Some((
        Declaration::Former {
            parameters, tag, ..
        },
        _,
    ))) = declaration_of(reader.clock, global, world).await?
    else {
        // A declared type the table does not hold.
        return Ok((budget, Err(Stuck)));
    };
    let words = reader.within(words, global);
    let constructors = world.source(global.source).constructors(global.member);
    let constructor = move |index: usize| Global {
        source: global.source,
        member: constructors[index],
    };
    let former = (global, instance, parameters as usize);
    match constructors.len() {
        0 => Ok((budget, Ok(reader.empty(words, false)))),
        1 => {
            let only = constructor(0);
            constructor_record(reader, budget, words, former, only, arguments, world).await
        }
        count => {
            let mut budget = budget;
            let mut built = Array::new();
            for index in indices(0..count) {
                let each = constructor(index);
                let can;
                (budget, can) = built_at(reader, budget, former, each, arguments, world).await?;
                built = built.with(can, world);
            }
            let built = built.read(world);
            match built.iter().filter(|built| **built).count() {
                0 => return Ok((budget, Ok(reader.empty(words, false)))),
                1 => {
                    let alone = built
                        .iter()
                        .position(|built| *built)
                        .ok_or_else(|| fault(Wrong::Malformed))?;
                    let alone = constructor(alone);
                    return constructor_record(
                        reader, budget, words, former, alone, arguments, world,
                    )
                    .await;
                }
                _ => {}
            }
            let mut records = Array::new();
            for index in indices(0..count) {
                let each = constructor(index);
                let record;
                (budget, record) =
                    constructor_record(reader, budget, words, former, each, arguments, world)
                        .await?;
                match record {
                    Ok(record) => records = records.with(record, world),
                    Err(Stuck) => return Ok((budget, Err(Stuck))),
                }
            }
            let clock = reader.clock;
            let step = move |root: Root<'_, 'w>| {
                let reader = reader.in_run(root.region());
                root.begin(crate::features::properties::class::needs_tag(
                    reader,
                    clock,
                    (global, instance),
                ))
            };
            let (budget, needs_tag) = driven(None, budget, step, world).await?;
            Ok((
                budget,
                reader.choices(words, records.read(world), needs_tag.map_err(fault)?, tag),
            ))
        }
    }
}

/// The row of a former of the backend's table at its arguments.
#[rule]
fn table_row<'w, 'b>(
    reader: Reader<'w, 'b, ()>,
    budget: Budget,
    words: Words<'w>,
    table: Option<Table>,
    arguments: Array<Value>,
    world: &'w World<'b>,
) -> Result<(Budget, Found), Refusal> {
    let fault = move |wrong| world.block_fault(None, wrong);
    let store = &world.store;
    let arguments = arguments.read(world);
    let laid = match (table, arguments.len()) {
        (Some(Table::Byte), 0) => {
            Ok(reader.scalar(words, ScalarKind::Byte as usize, None, 1, None))
        }
        (Some(Table::Address), 1) => {
            let niche = Niche {
                offset: 0,
                width: WORD as u32,
                low: 1,
                high: u128::from(u64::MAX),
            };
            Ok(reader.scalar(words, ScalarKind::Address as usize, None, WORD, Some(niche)))
        }
        (Some(Table::Array), 2) => {
            let (held, count) = (arguments[0], arguments[1]);
            let (budget, count_head) =
                head_answered(None, budget, reader.under(count), world).await?;
            let Node::Natural { magnitude, .. } = store.node(count_head.map_err(fault)?) else {
                return Ok((budget, Err(Stuck)));
            };
            let Some(count_word) = natural::to_word(store.words(magnitude)) else {
                return Ok((budget, Err(Stuck)));
            };
            let read = (words.call, words.inside, reader.under(held));
            let (budget, element) = layout_answered(None, budget, read, world).await?;
            let element = match element.map_err(fault)? {
                Ok(element) => element,
                Err(Stuck) => return Ok((budget, Err(Stuck))),
            };
            let laid = match element.size.checked_mul(count_word) {
                Some(size) => Ok(Laid {
                    value: reader.node(
                        words.layout,
                        LayoutLink::Array as usize,
                        &[element.value, count],
                    ),
                    size,
                    align: element.align,
                    niche: None,
                }),
                None => Err(Stuck),
            };
            return Ok((budget, laid));
        }
        (Some(Table::Unaligned), 1) => {
            let read = (words.call, words.inside, reader.under(arguments[0]));
            let (budget, inner) = layout_answered(None, budget, read, world).await?;
            let laid = inner.map_err(fault)?.map(|inner| Laid {
                value: reader.node(words.layout, LayoutLink::Unaligned as usize, &[inner.value]),
                size: inner.size,
                align: 1,
                niche: inner.niche,
            });
            return Ok((budget, laid));
        }
        (Some(Table::Float), 1) => {
            let precision = arguments[0];
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(reader.in_run(region).head_constructor_number(precision))
            };
            let (budget, number) = driven(None, budget, step, world).await?;
            let laid = match number.map_err(fault)? {
                Some(0) => {
                    Ok(reader.scalar(words, ScalarKind::Number as usize, Some(false), 4, None))
                }
                Some(1) => {
                    Ok(reader.scalar(words, ScalarKind::Number as usize, Some(false), WORD, None))
                }
                _ => Err(Stuck),
            };
            return Ok((budget, laid));
        }
        _ => Err(Stuck),
    };
    Ok((budget, laid))
}

/// Whether a constructor of a `type` at its arguments can be built: the
/// property `Built` of each of its fields, asked in turn.
#[rule]
fn built_at<'w, 'b>(
    reader: Reader<'w, 'b, ()>,
    budget: Budget,
    (_, instance, parameters): (Global, Instance, usize),
    constructor: Global,
    arguments: Array<Value>,
    world: &'w World<'b>,
) -> Result<(Budget, bool), Refusal> {
    let fault = move |wrong| world.block_fault(None, wrong);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(reader.in_run(region).declared_type(constructor, instance))
    };
    let (mut budget, declared) = driven(None, budget, step, world).await?;
    let Node::FunctionType { closure, .. } = world.store.node(declared.map_err(fault)?) else {
        return Ok((budget, true));
    };
    let Some(given) = arguments.read(world).get(..parameters) else {
        return Err(fault(Wrong::Malformed));
    };
    let mut inner = reader;
    let mut values = Array::of(given.iter().copied(), world);
    for _ in indices(parameters..reader.binders(closure)) {
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(
                inner
                    .in_run(region)
                    .binder_type(closure, values.read(world)),
            )
        };
        let type_;
        (budget, type_) = driven(None, budget, step, world).await?;
        let type_ = type_.map_err(fault)?;
        let question = world.property(Property::Built, type_, inner.context, inner.clock);
        if Answered::of(answer_of(None, Wanted::Property(question), world).await?).0 == 0 {
            return Ok((budget, false));
        }
        let (inside, variable) = inner.bound(type_);
        inner = inside;
        values = values.with(variable, world);
    }
    Ok((budget, true))
}

/// The record of a constructor of a `type` at its arguments, each
/// field's class read at the parameters as declared.
#[rule]
fn constructor_record<'w, 'b>(
    reader: Reader<'w, 'b, ()>,
    budget: Budget,
    words: Words<'w>,
    former: (Global, Instance, usize),
    constructor: Global,
    arguments: Array<Value>,
    world: &'w World<'b>,
) -> Result<(Budget, Found), Refusal> {
    let fault = move |wrong| world.block_fault(None, wrong);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(reader.in_run(region).declared_fields(
            former,
            constructor,
            arguments.read(world),
        ))
    };
    let (budget, declared) = driven(None, budget, step, world).await?;
    let declared = declared
        .map_err(fault)?
        .map(|(closure, given, (at, declared))| {
            let declared = (Reader::of(world, at), Array::of(declared, world));
            (closure, (Array::of(given, world), Some(declared)))
        });
    match declared {
        // A constructor of no binder is a record of no field.
        None => Ok((budget, Ok(reader.empty(words, false)))),
        Some((closure, given)) => record(reader, budget, words, closure, given, world).await,
    }
}

/// The reader of a constructor's type as its `type` declares it, and the
/// values of its parameters there.
type Declared<'w, 'b> = (Reader<'w, 'b, ()>, Array<Value>);

/// The record of the binders of `closure` past those `given`, each
/// field's class read at `declared` where it is given, the binders before
/// it new variables there: each answer a field needs asked where it is
/// read.
#[rule]
fn record<'w, 'b>(
    reader: Reader<'w, 'b, ()>,
    budget: Budget,
    words: Words<'w>,
    closure: Closure,
    (given, declared): (Array<Value>, Option<Declared<'w, 'b>>),
    world: &'w World<'b>,
) -> Result<(Budget, Found), Refusal> {
    let fault = move |wrong| world.block_fault(None, wrong);
    let marks = binder_marks(world, closure).ok_or_else(|| fault(Wrong::Malformed))?;
    let marks = Array::of(marks, world);
    let mut budget = budget;
    let mut inner = reader;
    let mut values = given;
    let mut declared = declared;
    let mut fields: Array<Option<Laid>> = Array::new();
    // The facts the erased fields state, and the variable and width of
    // each unsigned field, for the niches the facts leave.
    let mut facts = Array::new();
    let mut unsigned: Array<Option<(Value, u32)>> = Array::new();
    for index in indices(given.len().min(marks.len())..marks.len()) {
        let mark = marks.read(world)[index];
        // The field's type, and its type as its `type` declares it.
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            let declared = declared.map(|(at, values)| (at.in_run(region), values));
            root.begin(field_types(inner.in_run(region), closure, values, declared))
        };
        let types;
        (budget, types) = driven(None, budget, step, world).await?;
        let (type_, class_type) = types.map_err(fault)?;
        // A field that holds, as its `type` declares it, a `type` whose
        // layout asks this one holds itself by value: it has no size.
        if let Some((declared_reader, _)) = declared
            && !matches!(mark, Some(Class::Ghost | Class::Tracked))
        {
            let inside = words.inside;
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(
                    declared_reader
                        .in_run(region)
                        .holds_inside(class_type, inside),
                )
            };
            let holds;
            (budget, holds) = driven(None, budget, step, world).await?;
            if holds.map_err(fault)? {
                return Ok((budget, Err(Stuck)));
            }
        }
        // A field that may be in the program has bytes where its type, at
        // the arguments, has.
        let erased = match mark {
            Some(Class::Ghost | Class::Tracked) => true,
            _ => {
                let at = declared.as_ref().map_or(inner, |(at, _)| *at);
                let class = world.property(Property::Class, class_type, at.context, at.clock);
                let class = answer_of(None, Wanted::Property(class), world).await?;
                TypeClass::of_word(Answered::of(class).0).in_program == Answer::No
            }
        };
        let (inside, variable) = inner.bound(type_);
        if erased {
            fields = fields.with(None, world);
            unsigned = unsigned.with(None, world);
            facts = facts.with(type_, world);
        } else {
            let read = (words.call, words.inside, inner.under(type_));
            let laid;
            (budget, laid) = layout_answered(None, budget, read, world).await?;
            match laid.map_err(fault)? {
                Ok(laid) => fields = fields.with(Some(laid), world),
                Err(Stuck) => return Ok((budget, Err(Stuck))),
            }
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(number_of(inner.in_run(region), type_))
            };
            let number;
            (budget, number) = driven(None, budget, step, world).await?;
            let width = match number.map_err(fault)? {
                NumberType::Fixed {
                    signed: false,
                    bits,
                } => Some((variable, bits / 8)),
                _ => None,
            };
            unsigned = unsigned.with(width, world);
        }
        inner = inside;
        values = values.with(variable, world);
        if let Some((declared_reader, declared_values)) = &mut declared {
            let (inside, variable) = declared_reader.bound(class_type);
            *declared_reader = inside;
            *declared_values = declared_values.with(variable, world);
        }
    }
    // The values of each unsigned field the facts leave, and the record.
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(record_left(
            (reader.in_run(region), inner.in_run(region)),
            words,
            (facts, unsigned),
            fields,
        ))
    };
    let (budget, laid) = driven(None, budget, step, world).await?;
    Ok((budget, laid.map_err(fault)?))
}

/// The type of the next field of the binders of `closure`, the fields
/// before it `values`, read by `inner`, and its type as its `type`
/// declares it, read at `declared` where it is given.
#[waits]
fn field_types<'w, 'b>(
    inner: Reader<'w, 'b>,
    closure: Closure,
    values: Array<Value>,
    declared: Option<(Reader<'w, 'b>, Array<Value>)>,
) -> Result<(Value, Value), Wrong> {
    let world = inner.world;
    let type_ = inner.binder_type(closure, values.read(world)).await?;
    let class_type = match declared {
        Some((at, at_values)) => at.binder_type(closure, at_values.read(world)).await?,
        None => type_,
    };
    Ok((type_, class_type))
}

/// The number type `type_` is at its weak head, read by `inner`.
#[waits]
fn number_of<'w, 'b>(inner: Reader<'w, 'b>, type_: Value) -> Result<NumberType, Wrong> {
    let head = inner.weak_head(type_).await?;
    inner.number_type(head).await
}

/// The record of `fields` laid out, with the values the `facts` leave
/// each `unsigned` field, read by `inner`; stuck where no value is left.
#[waits]
fn record_left<'w, 'b>(
    (reader, inner): (Reader<'w, 'b>, Reader<'w, 'b>),
    words: Words<'w>,
    (facts, unsigned): (Array<Value>, Array<Option<(Value, u32)>>),
    fields: Array<Option<Laid>>,
) -> Result<Found, Wrong> {
    let world = inner.world;
    let (facts, unsigned) = (facts.read(world), unsigned.read(world));
    let left = match unsigned.iter().any(Option::is_some) && !facts.is_empty() {
        true => match inner.left_by_facts(facts, unsigned).await? {
            Some(found) => Some(found),
            None => return Ok(Err(Stuck)),
        },
        false => None,
    };
    reader.record_laid(words, fields.read(world).to_vec(), left)
}

/// The mark of each binder of the form of a closure, a function type or
/// a tuple type.
fn binder_marks(world: &World<'_>, closure: Closure) -> Option<Vec<Option<Class>>> {
    match world.source(closure.source).form(closure.term) {
        luminus_terms::Form::FunctionType { binders, .. }
        | luminus_terms::Form::TupleType { binders } => Some(
            (0..binders.len())
                .map(|index| binders.get(index).mark)
                .collect(),
        ),
        _ => None,
    }
}

impl World<'_> {
    /// What the answer of a layout's question reads as.
    fn laid(&self, answer: ValueId) -> Found {
        <LaidOut as luminus_rules::Value>::of(answer)
            .0
            .map(|laid| *self.layouts.laid.get(laid))
            .ok_or(Stuck)
    }
}

impl<'w, 'b> Reader<'w, 'b> {
    /// A call of the member stated `layout` at `type_`, computed; none
    /// where it is stuck.
    #[waits]
    pub(crate) fn layout_call(
        self,
        call: (Global, Instance),
        type_: Value,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some(found) = self.layout_words(call).await? else {
            return Ok(None);
        };
        let words = self.words(call, Inside::NONE, found);
        let type_ = self.weak_head(type_).await?;
        // An array and `Unaligned` hold the call at what they hold.
        let held =
            self.table_former(type_)
                .await?
                .and_then(|(_, _, known, arguments)| match known {
                    Known::Former { table, .. }
                        if matches!(table, Some(Table::Array | Table::Unaligned)) =>
                    {
                        Some((table, self.freeze(&arguments)))
                    }
                    _ => None,
                });
        if let Some((table, arguments)) = held {
            let reader = self;
            let class = reader.class_answer(type_).await?;
            match class.in_program {
                Answer::Maybe => return Ok(None),
                Answer::No => return Ok(Some(self.empty(words, true).value)),
                Answer::Yes => {}
            }
            let at = |of: Value| {
                store.value(Node::Waits {
                    head: Head::Global(call.0, call.1),
                    spine: store.extend(Spine::NONE, Elimination::Apply(store.values(&[of]))),
                })
            };
            match (table, arguments) {
                (Some(Table::Array), [held, count]) => {
                    return Ok(Some(self.node(
                        words.layout,
                        LayoutLink::Array as usize,
                        &[at(*held), *count],
                    )));
                }
                (Some(Table::Unaligned), [inner]) => {
                    return Ok(Some(self.node(
                        words.layout,
                        LayoutLink::Unaligned as usize,
                        &[at(*inner)],
                    )));
                }
                _ => return Ok(None),
            }
        }
        Ok(self
            .layout_answer((call, Inside::NONE), type_)
            .await?
            .ok()
            .map(|laid| laid.value))
    }

    /// The layout of `type_` inside a record, as its question answered.
    #[waits]
    fn layout_answer(
        self,
        (call, inside): ((Global, Instance), Inside),
        type_: Value,
    ) -> Result<Found, Wrong> {
        let type_ = self.weak_head(type_).await?;
        let question = self.laying(call, inside, type_);
        let answer = self.reply(Wanted::Layout(question)).await?;
        Ok(self.world.laid(answer))
    }

    /// `Layout`, the kind of a scalar, its flag and the `Natural`, read
    /// off the declared type of `layout` and the fields of `.Scalar`.
    #[waits]
    fn layout_words(
        self,
        call: (Global, Instance),
    ) -> Result<Option<([(Global, Instance); 3], Global)>, Wrong> {
        let declared = self.declared_type(call.0, call.1).await?;
        let (_, result) = self.ends_in(declared).await?;
        let Some(layout) = self.former_and_constructors(result) else {
            return Ok(None);
        };
        let Some((kind, size)) = self
            .constructor_binders(layout, LayoutLink::Scalar as usize)
            .await?
            .and_then(|scalar| match scalar[..] {
                [kind, size, ..] => Some((kind, size)),
                _ => None,
            })
        else {
            return Ok(None);
        };
        let (Some(kind), Some(natural)) = (
            self.former_and_constructors(kind),
            self.former_and_constructors(size),
        ) else {
            return Ok(None);
        };
        let Some(flag) = self
            .constructor_binders(kind, ScalarKind::Number as usize)
            .await?
            .and_then(|number| {
                number
                    .first()
                    .and_then(|flag| self.former_and_constructors(*flag))
            })
        else {
            return Ok(None);
        };
        if layout.2.len() <= LayoutLink::End as usize
            || kind.2.len() <= ScalarKind::Code as usize
            || flag.2.len() != 2
        {
            return Ok(None);
        }
        Ok(Some((
            [(layout.0, layout.1), (kind.0, kind.1), (flag.0, flag.1)],
            natural.0,
        )))
    }

    /// A `type` of no argument at its weak head, with its constructors.
    fn former_and_constructors(self, value: Value) -> Option<(Global, Instance, &'w [Member])> {
        let (global, instance, arguments) = self.rigid_parts(value)?;
        if !arguments.is_empty() {
            return None;
        }
        let constructors = self.world.source(global.source).constructors(global.member);
        Some((global, instance, constructors))
    }

    /// The types of the fields of a constructor of a `type` of no
    /// binder, each at its weak head, read where none names another.
    #[waits]
    fn constructor_binders(
        self,
        (former, instance, constructors): (Global, Instance, &'w [Member]),
        number: usize,
    ) -> Result<Option<Vec<Value>>, Wrong> {
        let Some(member) = constructors.get(number) else {
            return Ok(None);
        };
        let constructor = Global {
            source: former.source,
            member: *member,
        };
        let declared = self.declared_type(constructor, instance).await?;
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(None);
        };
        let unnamed = self.store().variable(u32::MAX);
        let count = self.binders(closure);
        let unnamed = self.freeze_each(std::iter::repeat_n(unnamed, count));
        let mut types: &[Value] = &[];
        for index in 0..count {
            let type_ = self.binder_type(closure, &unnamed[..index]).await?;
            types = self.with(types, self.weak_head(type_).await?);
        }
        Ok(Some(types.to_vec()))
    }

    /// The layout of an integer of closed sign and width: a number of
    /// its bytes.
    #[waits]
    fn fixed_integer<'a>(
        self,
        words: Words<'w>,
        (global, instance): (Global, Instance),
        arguments: &'a [Value],
    ) -> Result<Found, Wrong> {
        let mentioned = self.mention(global, instance).await?;
        let type_ = self.apply(mentioned, arguments).await?;
        Ok(match self.number_type(type_).await? {
            NumberType::Fixed { signed, bits } => Ok(self.scalar(
                words,
                ScalarKind::Number as usize,
                Some(signed),
                u64::from(bits / 8),
                None,
            )),
            _ => Err(Stuck),
        })
    }

    /// A value of `Layout` at its weak head: the link it is and its
    /// fields; none where it is no link this module reads.
    #[waits]
    pub(crate) fn layout_link(
        self,
        value: Value,
    ) -> Result<Option<(LayoutLink, Vec<Value>)>, Wrong> {
        let value = self.weak_head(value).await?;
        let Some(number) = self.constructor_number(value).await? else {
            return Ok(None);
        };
        let Some((_, _, fields)) = self.rigid_parts(value) else {
            return Ok(None);
        };
        let link = match number {
            0 => LayoutLink::Scalar,
            1 => LayoutLink::Array,
            2 => LayoutLink::Unaligned,
            3 => LayoutLink::Record,
            4 => LayoutLink::Field,
            5 => LayoutLink::Erased,
            6 => LayoutLink::End,
            7 => LayoutLink::Tagged,
            8 => LayoutLink::Untagged,
            9 => LayoutLink::Choice,
            10 => LayoutLink::Last,
            11 => LayoutLink::Niche,
            _ => return Ok(None),
        };
        Ok(Some((link, fields)))
    }

    /// The binders of a constructor of a `type` at its arguments: its
    /// type's closure, the parameters given, and the reader and the
    /// variables of the parameters as declared, the binders of the
    /// former's type. None for a constructor of no binder.
    #[allow(clippy::type_complexity)]
    #[waits]
    fn declared_fields<'a>(
        self,
        (former, instance, parameters): (Global, Instance, usize),
        constructor: Global,
        arguments: &'a [Value],
    ) -> Result<Option<(Closure, Vec<Value>, (ReadUnder<()>, Vec<Value>))>, Wrong> {
        let declared = self.declared_type(constructor, instance).await?;
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(None);
        };
        let Some(given) = arguments.get(..parameters) else {
            return Err(Wrong::Malformed);
        };
        let former_type = self.declared_type(former, instance).await?;
        let former_type = self.weak_head(former_type).await?;
        let mut declared_reader = self;
        let mut declared_values: &[Value] = &[];
        if let Node::FunctionType {
            closure: former_closure,
            ..
        } = self.store().node(former_type)
        {
            for _ in 0..parameters {
                let type_ = declared_reader
                    .binder_type(former_closure, declared_values)
                    .await?;
                let (inside, variable) = declared_reader.bound(type_);
                declared_reader = inside;
                declared_values = self.with(declared_values, variable);
            }
        }
        if declared_values.len() != parameters {
            return Err(Wrong::Malformed);
        }
        Ok(Some((
            closure,
            given.to_vec(),
            (declared_reader.under(()), declared_values.to_vec()),
        )))
    }

    /// The record of fields laid out in order, the erased ones none, with
    /// the values the facts `left` each unsigned field.
    fn record_laid(
        self,
        words: Words<'_>,
        mut fields: Vec<Option<Laid>>,
        left: Option<Vec<Option<LeftValues>>>,
    ) -> Result<Found, Wrong> {
        for (field, values) in fields.iter_mut().zip(left.into_iter().flatten()) {
            if let (Some(field), Some(values)) = (field.as_mut(), values) {
                field.niche = values.niche();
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
                return Ok(Err(Stuck));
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
                return Ok(Err(Stuck));
            };
            offset = end;
            align = align.max(field.align);
        }
        let Some(size) = round_up(offset, align) else {
            return Ok(Err(Stuck));
        };
        let mut chain = self.node(words.layout, LayoutLink::End as usize, &[]);
        for (field, at) in fields.iter().zip(&offsets).rev() {
            self.region.spend(1).map_err(|Spent| Wrong::Bound)?;
            chain = match field {
                Some(field) => {
                    let at = self.number(words, u128::from(*at));
                    self.node(
                        words.layout,
                        LayoutLink::Field as usize,
                        &[at, field.value, chain],
                    )
                }
                None => self.node(words.layout, LayoutLink::Erased as usize, &[chain]),
            };
        }
        let (size_value, align_value) = (
            self.number(words, u128::from(size)),
            self.number(words, u128::from(align)),
        );
        Ok(Ok(Laid {
            value: self.node(
                words.layout,
                LayoutLink::Record as usize,
                &[chain, size_value, align_value],
            ),
            size,
            align,
            niche,
        }))
    }

    /// Whether `type_`, a field's type as its `type` declares it, holds
    /// one of the `type`s of `inside` at any depth of the arguments of
    /// its formers and of the fields of its tuple types, but behind an
    /// address. A loop over a stack of the types still to read.
    #[waits]
    fn holds_inside(self, type_: Value, inside: Inside) -> Result<bool, Wrong> {
        let Some(inside) = inside.0 else {
            return Ok(false);
        };
        let world = self.world;
        let formers = world.layouts.inside.get(inside);
        let store = self.store();
        // The types still to read, each with where it is read.
        let mut stack = Chain::EMPTY.with(self, (self.under(()), type_));
        while let Some(((read, at), rest)) = stack.pop() {
            stack = rest;
            let reader = Reader::of(world, read).in_run(self.region);
            let at = reader.weak_head(at).await?;
            if let Node::TupleType(closure) = store.node(at) {
                let mut inner = reader;
                let mut values = FrozenArray::new();
                for _ in 0..reader.binders(closure) {
                    let field = inner.binder_type(closure, values.read()).await?;
                    stack = stack.with(self, (inner.under(()), field));
                    let (inside, variable) = inner.bound(field);
                    inner = inside;
                    values = values.push(self, variable);
                }
                continue;
            }
            let Some((global, _, arguments)) = self.applied(at) else {
                continue;
            };
            if formers.contains(&global) {
                return Ok(true);
            }
            if !matches!(
                self.known(global),
                Some(Known::Former {
                    table: Some(Table::Address),
                    ..
                })
            ) {
                for argument in arguments {
                    stack = stack.with(self, (read, argument));
                }
            }
        }
        Ok(false)
    }

    /// The values the facts of the erased fields of a record leave each
    /// unsigned field, given by its variable and width: each fact read by
    /// decided arithmetic, and an `Equal` at the field's own type of the
    /// field and a closed number, or its negation, as the comparison.
    /// None where the reading wants what a `depth` reaches.
    #[waits]
    fn left_by_facts<'a>(
        self,
        facts: &'a [Value],
        unsigned: &'a [Option<(Value, u32)>],
    ) -> Result<Option<Vec<Option<LeftValues>>>, Wrong> {
        // What each fact relates, where it is an `Equal` at a field's type
        // of a value and a closed number, or its negation.
        let mut relations = FrozenArray::new();
        for fact in facts {
            relations = relations.push(self, self.relation(*fact).await?);
        }
        let read = self.freeze_each(
            facts
                .iter()
                .zip(relations.iter())
                .filter(|(_, relation)| relation.is_none())
                .map(|(fact, _)| *fact),
        );
        let reading = if read.is_empty() {
            None
        } else {
            match Hole::new(self).read_facts(read).await? {
                Ok(reading) => Some(self.own(reading)),
                Err(_) => return Ok(None),
            }
        };
        // The variable whose number each atom read is, where it is one.
        let mut numbers = FrozenArray::new();
        if let Some(reading) = reading {
            for (atom, _) in reading.atom_unknowns() {
                numbers = numbers.push(self, self.number_of(*atom).await?);
            }
        }
        let mut left: Vec<Option<LeftValues>> = unsigned
            .iter()
            .map(|field| field.map(|(_, width)| LeftValues::all(width)))
            .collect();
        for (equal, side, number) in relations.iter().flatten() {
            if let Some(field) = field_of(unsigned, *side)
                && let Some(values) = left[field].as_mut()
            {
                if *equal {
                    values.lowest = values.lowest.max(*number);
                    values.highest = values.highest.min(*number);
                } else {
                    values.out.push(*number);
                }
            }
        }
        let Some(reading) = reading else {
            return Ok(Some(left));
        };
        // The field whose number each unknown is.
        let mut fields = vec![None; reading.problem.unknowns as usize];
        for (&(_, unknown), number) in reading.atom_unknowns().iter().zip(numbers.iter()) {
            if let Some(variable) = *number
                && let Some(field) = field_of(unsigned, variable)
                && let Some(slot) = fields.get_mut(unknown as usize)
            {
                *slot = Some(field);
            }
        }
        let of_one = |form: &luminus_terms::arithmetic::Form| match form.terms[..] {
            [(unknown, ref coefficient)] => fields
                .get(unknown as usize)
                .copied()
                .flatten()
                .map(|field| (field, saturated(coefficient), saturated(&form.constant))),
            _ => None,
        };
        for (at, form) in reading.problem.facts.iter().enumerate() {
            // `a·x + b >= 0`, or `> 0` where it is strict.
            let strict = i128::from(reading.problem.is_strict(at));
            if let Some((field, a, b)) = of_one(form)
                && a != 0
                && let Some(values) = left[field].as_mut()
            {
                let b = b - strict;
                if a > 0 {
                    values.lowest = values
                        .lowest
                        .max((-b).div_euclid(a) + i128::from((-b).rem_euclid(a) != 0));
                } else {
                    values.highest = values.highest.min(b.div_euclid(-a));
                }
            }
        }
        for form in &reading.problem.differences {
            // `a·x + b != 0`.
            if let Some((field, a, b)) = of_one(form)
                && a != 0
                && let Some(values) = left[field].as_mut()
                && (-b).rem_euclid(a) == 0
            {
                values.out.push((-b).div_euclid(a));
            }
        }
        Ok(Some(left))
    }

    /// The variable a number of a fixed integer reads, where `atom` is
    /// one: a call of the `natural` or the `integer` of a word on it.
    #[waits]
    fn number_of(self, atom: Value) -> Result<Option<Value>, Wrong> {
        let atom = self.weak_head(atom).await?;
        let store = self.store();
        let Node::Waits {
            head: Head::Global(global, _),
            spine,
        } = store.node(atom)
        else {
            return Ok(None);
        };
        if !matches!(
            self.known(global),
            Some(Known::NumberOf {
                number: luminus_terms::NumberOf::Natural { .. }
                    | luminus_terms::NumberOf::Integer { .. },
                ..
            })
        ) {
            return Ok(None);
        }
        let [Elimination::Apply(arguments)] = store.eliminations(spine)[..] else {
            return Ok(None);
        };
        let Some(read) = store.list(arguments).last() else {
            return Ok(None);
        };
        Ok(Some(self.weak_head(*read).await?))
    }

    /// An `Equal` of a value and a closed word at one type, or the
    /// negation of one: whether it is the equality, the value, and the
    /// number of the word. None for any other fact.
    #[waits]
    fn relation(self, fact: Value) -> Result<Option<(bool, Value, i128)>, Wrong> {
        let store = self.store();
        let fact = self.weak_head(fact).await?;
        let (equal, equation) = match store.node(fact) {
            Node::FunctionType { closure, .. } if self.binders(closure) == 1 => {
                let binder = self.binder_type(closure, &[]).await?;
                let (inside, variable) = self.bound(binder);
                let result = inside.result(closure, self.freeze(&[variable])).await?;
                let result = inside.weak_head(result).await?;
                match store.node(result) {
                    Node::Rigid { global, .. }
                        if matches!(self.known(global), Some(Known::Empty)) =>
                    {
                        (false, self.weak_head(binder).await?)
                    }
                    _ => return Ok(None),
                }
            }
            _ => (true, fact),
        };
        let Node::Rigid {
            global, arguments, ..
        } = store.node(equation)
        else {
            return Ok(None);
        };
        if !matches!(self.known(global), Some(Known::Equal { .. })) {
            return Ok(None);
        }
        let [_, left, right] = *store.list(arguments) else {
            return Ok(None);
        };
        let (left, right) = (self.weak_head(left).await?, self.weak_head(right).await?);
        for (side, other) in [(left, right), (right, left)] {
            if let Node::Word {
                negative: false,
                magnitude,
                ..
            } = store.node(other)
            {
                let number = saturated(&Integer::from_natural(store.words(magnitude)));
                return Ok(Some((equal, side, number)));
            }
        }
        Ok(None)
    }

    /// How the values of a type are held (the module's head); none where
    /// it is not read here.
    #[waits]
    pub(crate) fn held_as(self, type_: Value) -> Result<Option<Held>, Wrong> {
        self.held_among(type_, Chain::EMPTY).await
    }

    /// How the values of a type are held, the `type`s of `in_work` met
    /// already on the way to it.
    #[waits]
    fn held_among(self, type_: Value, in_work: Chain<'w, Global>) -> Result<Option<Held>, Wrong> {
        let store = self.store();
        let type_ = self.weak_head(type_).await?;
        match store.node(type_) {
            Node::Sort { .. } => Ok(Some(Held::Ghost)),
            Node::FunctionType { kind, .. } => Ok(Some(if kind == Kind::Runs {
                Held::Program
            } else {
                Held::Ghost
            })),
            Node::TupleType(closure) => self.held_by_fields(closure, &[], in_work).await,
            Node::Rigid { .. } | Node::Waits { .. } if self.held_by_former(type_) => {
                let Some((global, instance, arguments)) =
                    self.applied(type_).map(|(global, instance, arguments)| {
                        (global, instance, self.freeze(&arguments))
                    })
                else {
                    return Ok(None);
                };
                let table = match (self.known(global), arguments) {
                    (Some(Known::FixedInteger { .. }), _) => return Ok(Some(Held::Program)),
                    (
                        Some(Known::Former {
                            table: Some(Table::Array),
                            ..
                        }),
                        [held, count],
                    ) => Some((*held, *count)),
                    (Some(Known::Former { table: Some(_), .. }), _) => {
                        return Ok(Some(Held::Program));
                    }
                    _ => None,
                };
                if let Some((held, count)) = table {
                    let count = self.weak_head(count).await?;
                    if let Node::Natural { magnitude, .. } = store.node(count)
                        && store.words(magnitude).is_empty()
                    {
                        return Ok(Some(Held::Program));
                    }
                    return self.held_among(held, in_work).await;
                }
                let declared = self.declared_type(global, instance).await?;
                let (_, sort) = self.ends_in(declared).await?;
                let Node::Sort { class, .. } = store.node(sort) else {
                    return Ok(None);
                };
                match (class, self.declaration(global).await?) {
                    (Some(class), _) => Ok(Some(held_of_class(class))),
                    (None, Some((Declaration::Former { parameters, .. }, _))) => {
                        self.held_by_constructors(
                            (global, instance),
                            arguments,
                            parameters,
                            in_work,
                        )
                        .await
                    }
                    (None, _) => Ok(None),
                }
            }
            Node::Waits { .. } => {
                let Some(sort) = self.type_of(type_).await? else {
                    return Ok(None);
                };
                let sort = self.weak_head(sort).await?;
                Ok(match store.node(sort) {
                    Node::Sort { class: None, .. } => Some(Held::Program),
                    Node::Sort {
                        class: Some(class), ..
                    } => Some(held_of_class(class)),
                    _ => None,
                })
            }
            _ => Ok(None),
        }
    }

    /// Whether a type at its weak head is read by its former: a `type`
    /// applied, or a declared former the block states it knows.
    fn held_by_former(self, type_: Value) -> bool {
        match self.store().node(type_) {
            Node::Rigid { .. } => true,
            _ => self.applied(type_).is_some_and(|(global, _, _)| {
                matches!(
                    self.known(global),
                    Some(Known::Former { .. } | Known::FixedInteger { .. })
                )
            }),
        }
    }

    /// How a `type` of no mark is held, by the fields of its
    /// constructors at its arguments.
    #[waits]
    fn held_by_constructors(
        self,
        (former, instance): (Global, Instance),
        arguments: &'w [Value],
        parameters: u32,
        in_work: Chain<'w, Global>,
    ) -> Result<Option<Held>, Wrong> {
        if in_work.last_first().any(|met| met == former) {
            return Ok(Some(Held::Ghost));
        }
        let Some(given) = arguments.get(..parameters as usize) else {
            return Err(Wrong::Malformed);
        };
        let constructors = self.world.source(former.source).constructors(former.member);
        // The `type`s met on the way, this one among them.
        let inside = in_work.with(self, former);
        let mut held = Some(Held::Ghost);
        for member in constructors {
            let constructor = Global {
                source: former.source,
                member: *member,
            };
            let declared = self.declared_type(constructor, instance).await?;
            // A constructor of no binder has no field.
            let Node::FunctionType { closure, .. } = self.store().node(declared) else {
                continue;
            };
            let fields = self.held_by_fields(closure, given, inside).await?;
            held = match (held, fields) {
                (Some(Held::Program), _) | (_, Some(Held::Program)) => Some(Held::Program),
                (None, _) | (_, None) => None,
                (Some(Held::Token), _) | (_, Some(Held::Token)) => Some(Held::Token),
                (Some(Held::Ghost), Some(Held::Ghost)) => Some(Held::Ghost),
            };
        }
        // A token used once in a `type` of several constructors may need a
        // tag, which puts it in the program.
        if held == Some(Held::Token) && constructors.len() > 1 {
            return Ok(None);
        }
        Ok(held)
    }

    /// How the binders of `closure` past `given` hold their values, each
    /// as its mark holds it: in the program where one is, a token where
    /// one is, and not at all otherwise.
    #[waits]
    fn held_by_fields(
        self,
        closure: Closure,
        given: &'w [Value],
        in_work: Chain<'w, Global>,
    ) -> Result<Option<Held>, Wrong> {
        let marks = match self.world.source(closure.source).form(closure.term) {
            luminus_terms::Form::FunctionType { binders, .. }
            | luminus_terms::Form::TupleType { binders } => {
                self.freeze_each((0..binders.len()).map(|index| binders.get(index).mark))
            }
            _ => return Err(Wrong::Malformed),
        };
        let mut reader = self;
        let mut values = given;
        let mut held = Some(Held::Ghost);
        for index in given.len()..marks.len() {
            let mark = marks[index];
            let type_ = reader.binder_type(closure, values).await?;
            let field = match mark {
                Some(Class::Ghost | Class::Proposition) => Some(Held::Ghost),
                Some(Class::Tracked) => Some(Held::Token),
                _ => reader.held_among(type_, in_work).await?,
            };
            held = match (held, field) {
                (Some(Held::Program), _) | (_, Some(Held::Program)) => Some(Held::Program),
                (None, _) | (_, None) => None,
                (Some(Held::Token), _) | (_, Some(Held::Token)) => Some(Held::Token),
                (Some(Held::Ghost), Some(Held::Ghost)) => Some(Held::Ghost),
            };
            let (inside, variable) = reader.bound(type_);
            reader = inside;
            values = self.with(values, variable);
        }
        Ok(held)
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// `words` inside the layout of the `type` `global` too.
    fn within(self, words: Words<'w>, global: Global) -> Words<'w> {
        let outer = words
            .inside
            .0
            .map_or(&[][..], |id| &**self.world.layouts.inside.get(id));
        let mut within = outer.to_vec();
        within.push(global);
        Words {
            inside: Inside(Some(self.world.layouts.inside.intern(within.into()))),
            ..words
        }
    }

    /// The records of several constructors: with no tag, in the niche
    /// shape, or in the tag shape.
    fn choices(
        self,
        words: Words<'_>,
        records: &[Laid],
        needs_tag: bool,
        stated: Option<u8>,
    ) -> Found {
        let align = records.iter().map(|record| record.align).max().unwrap_or(1);
        let largest = records.iter().map(|record| record.size).max().unwrap_or(0);
        let mut chain = self.node(
            words.layout,
            LayoutLink::Last as usize,
            &[records[records.len() - 1].value],
        );
        for record in records[..records.len() - 1].iter().rev() {
            chain = self.node(
                words.layout,
                LayoutLink::Choice as usize,
                &[record.value, chain],
            );
        }
        if !needs_tag {
            let size = round_up(largest, align).ok_or(Stuck)?;
            let value = self.node(
                words.layout,
                LayoutLink::Untagged as usize,
                &[
                    chain,
                    self.number(words, u128::from(size)),
                    self.number(words, u128::from(align)),
                ],
            );
            return Ok(Laid {
                value,
                size,
                align,
                niche: None,
            });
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
            let size = round_up(records[held].size, align).ok_or(Stuck)?;
            let value = self.node(
                words.layout,
                LayoutLink::Niche as usize,
                &[
                    chain,
                    self.number(words, held as u128),
                    self.number(words, u128::from(niche.offset)),
                    self.number(words, u128::from(niche.width)),
                    self.number(words, low),
                    self.number(words, u128::from(size)),
                    self.number(words, u128::from(align)),
                ],
            );
            return Ok(Laid {
                value,
                size,
                align,
                niche: Some(Niche { low, ..niche }),
            });
        }
        let last = others;
        let tag: u32 = match stated {
            // A stated tag that does not hold the last constructor lays
            // nothing out.
            Some(bytes) if last >> (8 * u32::from(bytes)).min(127) != 0 => return Err(Stuck),
            Some(bytes) => u32::from(bytes),
            None if last >> 8 == 0 => 1,
            None if last >> 16 == 0 => 2,
            None if last >> 32 == 0 => 4,
            None => WORD as u32,
        };
        let start = round_up(u64::from(tag), align).ok_or(Stuck)?;
        let align = align.max(u64::from(tag));
        let size = start
            .checked_add(largest)
            .and_then(|end| round_up(end, align))
            .ok_or(Stuck)?;
        let value = self.node(
            words.layout,
            LayoutLink::Tagged as usize,
            &[
                chain,
                self.number(words, u128::from(tag)),
                self.number(words, u128::from(start)),
                self.number(words, u128::from(size)),
                self.number(words, u128::from(align)),
            ],
        );
        Ok(Laid {
            value,
            size,
            align,
            niche: Some(Niche {
                offset: 0,
                width: tag,
                low: 0,
                high: last,
            }),
        })
    }
}

impl Reader<'_, '_> {
    /// The number of the constructor a value is of, at its weak head.
    #[waits]
    pub(crate) fn constructor_number(self, value: Value) -> Result<Option<u32>, Wrong> {
        let Some((global, _, _)) = self.rigid_parts(value) else {
            return Ok(None);
        };
        Ok(match self.declaration_whole(global).await? {
            Some((Declaration::Constructor { number, .. }, _)) => Some(number),
            _ => None,
        })
    }

    /// The number of the constructor `value` is of, read at its weak head.
    #[waits]
    fn head_constructor_number(self, value: Value) -> Result<Option<u32>, Wrong> {
        let head = self.weak_head(value).await?;
        self.constructor_number(head).await
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// The constructor at `number` of a `type` of no binder applied.
    fn node(
        self,
        (former, instance, constructors): (Global, Instance, &[Member]),
        number: usize,
        fields: &[Value],
    ) -> Value {
        let constructor = Global {
            source: former.source,
            member: constructors[number],
        };
        // A `type` the layout table names is no `Natural`.
        self.rigid(constructor, instance, fields)
    }

    fn number(self, words: Words<'_>, number: u128) -> Value {
        let mut digits = natural::from_word(number as u64);
        let high = (number >> 64) as u64;
        if high != 0 {
            digits = natural::sum(
                &digits,
                &natural::shifted_left(&natural::from_word(high), 64),
            );
        }
        self.natural_number(words.natural, &digits)
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// The question of the layout of `type_` inside a record, read where
    /// this reader reads.
    pub(crate) fn laying(self, call: (Global, Instance), inside: Inside, type_: Value) -> Laying {
        Laying(self.world.layouts.asked.intern(LayoutAsked {
            call,
            inside,
            read: ReadUnder {
                subject: type_,
                clock: self.clock,
                refinements: self.refinements,
                context: self.context,
                depth: self.depth,
            },
        }))
    }

    /// `.Scalar(kind, size, size)`.
    fn scalar(
        self,
        words: Words<'_>,
        kind: usize,
        signed: Option<bool>,
        size: u64,
        niche: Option<Niche>,
    ) -> Laid {
        let fields: Vec<Value> = signed
            .map(|signed| self.node(words.flag, usize::from(!signed), &[]))
            .into_iter()
            .collect();
        let kind = self.node(words.kind, kind, &fields);
        let bytes = self.number(words, u128::from(size));
        Laid {
            value: self.node(
                words.layout,
                LayoutLink::Scalar as usize,
                &[kind, bytes, bytes],
            ),
            size,
            align: size,
            niche,
        }
    }

    /// The record of no byte: of a type not in the program, with its one
    /// link `.Erased(.End)`, or of a `type` of no constructor.
    fn empty(self, words: Words<'_>, erased: bool) -> Laid {
        let mut fields = self.node(words.layout, LayoutLink::End as usize, &[]);
        if erased {
            fields = self.node(words.layout, LayoutLink::Erased as usize, &[fields]);
        }
        let (zero, one) = (self.number(words, 0), self.number(words, 1));
        Laid {
            value: self.node(
                words.layout,
                LayoutLink::Record as usize,
                &[fields, zero, one],
            ),
            size: 0,
            align: 1,
            niche: None,
        }
    }
}

/// The field of `unsigned` whose variable is `value`.
fn field_of(unsigned: &[Option<(Value, u32)>], value: Value) -> Option<usize> {
    unsigned
        .iter()
        .position(|field| field.is_some_and(|(variable, _)| variable == value))
}

/// How a class marked on a sort holds its values.
fn held_of_class(class: Class) -> Held {
    match class {
        Class::Free | Class::Linear => Held::Program,
        Class::Tracked => Held::Token,
        Class::Ghost | Class::Proposition => Held::Ghost,
    }
}

/// `value` rounded up to a multiple of `align`; none past `2^64`.
fn round_up(value: u64, align: u64) -> Option<u64> {
    let left = value.checked_rem(align)?;
    if left == 0 {
        Some(value)
    } else {
        value.checked_add(align - left)
    }
}

/// An integer as an `i128`, held at `2^100` past it: wider than any
/// fixed integer, so a bound past it bounds nothing.
fn saturated(value: &Integer) -> i128 {
    let held: i128 = 1 << 100;
    let (negative, magnitude) = value.parts();
    let mut number: i128 = 0;
    for &word in magnitude.iter().rev() {
        number = (number << 32) | i128::from(word);
        if number >= held {
            number = held;
            break;
        }
    }
    if negative { -number } else { number }
}
