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
//! Time: O(the nodes of the layout), each a step of the check; a record
//! with an unsigned field reads each of its erased fields once, and the
//! run left out is found in O(k log k) for `k` values put out. A call is
//! laid out once for each shape of its type while what it read holds
//! (`equation.rs`, One answer for each shape), so a `type` held by many
//! records is laid out once. Space: one value for each node.
//!
//! tidy(as_it_stands): the layout of a type, which is stuck where a part is not known yet and is
//! read where a comparison opens it: a step of a comparison or of a decider's reading: an unknown
//! it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation answers
//! blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::layout_node::{layout_node, layout_value, scalar_kind_value};
use luminus_conversion::rules_only::ConstructorsForRules;
use luminus_conversion::rules_only::KnownForRules;
use luminus_conversion::rules_only::PolynomialsForRules;
use luminus_conversion::rules_only::TelescopeForRules;
use luminus_conversion::rules_only::TypeOfWaitingForRules;
use luminus_structures::natural;
use luminus_terms::{ConstructorNumber, Declaration, Kind, Known, Table};
use luminus_values::value::ValueForm;

use crate::layout_node::{LayoutField, LayoutNode, ScalarField, ScalarKind, flag};
use crate::records::{Niche, declared_former, laid_choices, laid_constructor_record, laid_record};
use luminus_conversion::arithmetic::numbers::Numeric;
use luminus_conversion::class::Answer;
use luminus_conversion::constructors::{ConstructorsLaid, Waiting};
use luminus_conversion::layer::Converting;
use luminus_conversion::rules_only::ClassForRules;
use luminus_conversion::rules_only::WorkForRules;
use luminus_values::value::{Arguments, Elimination, Global, Rigid, RigidNode, Value};
use luminus_work::layer::Nesting;
use luminus_work::layer::ReadsWork;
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
// tidy(constant): the bytes of a word of the target, which an address and a code address are
// (language/compilation.md, Layout)
const WORD: u64 = 8;

/// The greatest alignment of a vector: what `malloc` gives on every
/// target, so a vector is laid out alike on each
/// (`language/compilation.md`, Layout).
// tidy(constant): the greatest alignment of a vector, which `malloc` gives on every target
// (language/compilation.md, Layout)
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

/// A layout found: its value, and what a record around it reads of it.
#[derive(Clone)]
pub struct Laid {
    pub(crate) value: Value,
    pub size: u64,
    pub(crate) align: u64,
    pub(crate) niche: Option<Niche>,
    /// How it crosses to C, where `Words::crossing` asked.
    pub c: Option<CType>,
}

/// Whether the type of a call of `layout` has a layout: none for any
/// other value. The checker asks it of the some-type a cell is at
/// (`language/memory.md`, A local with an address). O(the layout).
///
/// # Errors
///
/// At the bound of the check.
pub fn lays_out(check: &mut Converting<'_, '_>, call: Value) -> Result<Option<bool>, Wrong> {
    let Some(node) = check
        .force(call)?
        .as_it_stands()
        .member_applied(check.state().region())
    else {
        return Ok(None);
    };
    let Some(given) = node.arguments() else {
        return Ok(None);
    };
    if given.count() != 1 || !matches!(check.known_name(node.global()), Some(Known::Layout)) {
        return Ok(None);
    }
    let type_ = check
        .state()
        .region()
        .argument(given, 0)
        .ok_or(Wrong::malformed())?;
    let Some(words) = check.layout_words(node)? else {
        return Ok(None);
    };
    Ok(Some(
        check.laid(words, type_, &mut Laying::new())?.is_some(),
    ))
}

/// A call of `layout` at one type, computed; none where it is stuck
/// or is no such call.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub(crate) fn layout_call(
    check: &mut Converting<'_, '_>,
    member: RigidNode,
    runs: &[Arguments],
) -> Result<Option<Value>, Wrong> {
    let [run] = runs else {
        return Ok(None);
    };
    if run.count() != 1 {
        return Ok(None);
    }
    let type_ = check
        .state()
        .region()
        .argument(*run, 0)
        .ok_or(Wrong::malformed())?;
    let Some(words) = check.layout_words(member)? else {
        return Ok(None);
    };
    // An array and `Unaligned` hold the call at what they hold.
    if let Some(node) = check
        .weak_head(type_)?
        .as_it_stands()
        .member_applied(check.state().region())
    {
        let given = node.given();
        let table = match check.known_name(node.global()) {
            Some(Known::Former { table, .. }) => table,
            _ => None,
        };
        let argument = |check: &Converting<'_, '_>, at: u32| {
            check
                .state()
                .region()
                .argument(given, at)
                .ok_or(Wrong::malformed())
        };
        match (table, given.count()) {
            (Some(Table::Array), 2) if !erased(check, type_)? => {
                let element = layout_at(check, words, argument(check, 0)?)?;
                let count = argument(check, 1)?;
                return laid_node(check, words, LayoutNode::Array { element, count }).map(Some);
            }
            (Some(Table::Unaligned), 1) if !erased(check, type_)? => {
                let inner = layout_at(check, words, argument(check, 0)?)?;
                return laid_node(check, words, LayoutNode::Unaligned { inner }).map(Some);
            }
            _ => {}
        }
    }
    let mut laying = Laying::new();
    Ok(check
        .laid(words, type_, &mut laying)?
        .map(|laid| laid.value))
}

/// Where the layout of a type keeps its tag: where no field is (a
/// tag at offset 0, or no tag), in the niche of a field, or not known.
/// O(the layout).
///
/// # Errors
///
/// At the bound of the check.
/// (`tags.rs`, a shell a tag is read through.)
pub fn tag_bytes(check: &mut Converting<'_, '_>, of: Value) -> Result<TagBytes, Wrong> {
    let Some(member) = check.layout_member()? else {
        return Ok(TagBytes::Unknown);
    };
    let Some(words) = check.layout_words(member)? else {
        return Ok(TagBytes::Unknown);
    };
    let Some(laid) = check.laid(words, of, &mut Laying::new())? else {
        return Ok(TagBytes::Unknown);
    };
    Ok(match layout_node(check, laid.value)? {
        Some(LayoutNode::Niche { .. }) => TagBytes::Niche,
        Some(_) => TagBytes::Outside,
        None => TagBytes::Unknown,
    })
}

/// Whether a type is known to be of class `ghost` or `tracked`.
fn erased(check: &mut Converting<'_, '_>, type_: Value) -> Result<bool, Wrong> {
    Ok(check.in_program(type_)? == Some(Answer::No))
}

/// The call of `layout` at a type, as a value.
fn layout_at(check: &mut Converting<'_, '_>, words: Words, type_: Value) -> Result<Value, Wrong> {
    let function = Value::rigid(check.state_mut().rigid_member(words.call.mention()));
    let arguments = check.state_mut().run_of(&[type_]);
    let (writer, machine) = check.work_and_state();
    Ok(machine.eliminate_value(writer, function, Elimination::Apply(arguments))?)
}

/// The former at the head of a field of a constructor of a `type`
/// of no binder, the constructor and the field by their places.
fn field_former(
    check: &mut Converting<'_, '_>,
    former: Rigid,
    place: Option<(ConstructorNumber, u32)>,
) -> Result<Option<Rigid>, Wrong> {
    let Some((constructor, field)) = place else {
        return Ok(None);
    };
    let node = check.state().region()[former];
    let (writer, machine) = check.work_and_state();
    let mentions = machine.constructor_mentions(writer, node.mention());
    let mention = *constructor.item(&mentions).ok_or(Wrong::malformed())?;
    let (Some(mut telescope), _) = check.fields_of(node, mention)? else {
        return Ok(None);
    };
    let mut position = 0;
    while telescope.given() < telescope.count() {
        if position == field {
            let type_ = check.parameter(&telescope)?;
            return Ok(match check.weak_head(type_)?.as_it_stands() {
                ValueForm::Rigid(rigid) => Some(rigid),
                ValueForm::Sort(..)
                | ValueForm::Constructed(_)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Neutral(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => None,
            });
        }
        check.bind(&mut telescope)?;
        position += 1;
    }
    Ok(None)
}

/// A node of `Layout`.
pub(crate) fn laid_node(
    check: &mut Converting<'_, '_>,
    words: Words,
    node: LayoutNode<Value>,
) -> Result<Value, Wrong> {
    layout_value(check, words.layout, node)
}

/// A closed `Natural` of this value.
pub(crate) fn laid_number(
    check: &mut Converting<'_, '_>,
    words: Words,
    number: u128,
) -> Result<Value, Wrong> {
    let low = number as u64;
    let high = (number >> 64) as u64;
    let mut digits = natural::from_word(low);
    if high != 0 {
        digits = natural::sum(
            &digits,
            &natural::shifted_left(&natural::from_word(high), 64),
        );
    }
    Ok(check.state_mut().number(words.natural, &digits)?)
}

/// `.Scalar(kind, size, size)`, the kind with whether a number is
/// signed.
pub(crate) fn laid_scalar(
    check: &mut Converting<'_, '_>,
    words: Words,
    kind: ScalarKind<bool>,
    (size, align): (u64, u64),
    niche: Option<Niche>,
    c: CType,
) -> Result<Laid, Wrong> {
    let kind = match kind {
        ScalarKind::Number { signed } => {
            let flag_former = check.state().region()[words.flag];
            let (writer, machine) = check.work_and_state();
            let signed = machine.constructed(writer, flag_former, flag(signed), Arguments::NONE)?;
            ScalarKind::Number { signed }
        }
        ScalarKind::Byte {} => ScalarKind::Byte {},
        ScalarKind::Address {} => ScalarKind::Address {},
        ScalarKind::Code {} => ScalarKind::Code {},
    };
    let kind = scalar_kind_value(check, words.kind, kind)?;
    let size_value = laid_number(check, words, u128::from(size))?;
    let align_value = match align == size {
        true => size_value,
        false => laid_number(check, words, u128::from(align))?,
    };
    let value = laid_node(
        check,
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
pub(crate) fn laid_empty(
    check: &mut Converting<'_, '_>,
    words: Words,
    erased: bool,
) -> Result<Laid, Wrong> {
    let mut fields = laid_node(check, words, LayoutNode::End {})?;
    if erased {
        fields = laid_node(check, words, LayoutNode::Erased { rest: fields })?;
    }
    let zero = laid_number(check, words, 0)?;
    let one = laid_number(check, words, 1)?;
    let value = laid_node(
        check,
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

fn laid_here(
    check: &mut Converting<'_, '_>,
    words: Words,
    type_: Value,
    laying: &mut Laying,
) -> Result<Option<Laid>, Wrong> {
    check.state_mut().step()?;
    let type_ = check.weak_head(type_)?;
    if type_.as_it_stands().sort_parts().is_some() {
        return laid_empty(check, words, true).map(Some);
    }
    match check.in_program(type_)? {
        None | Some(Answer::Maybe) => return Ok(stuck_on(laying, type_)),
        Some(Answer::No) => return laid_empty(check, words, true).map(Some),
        Some(Answer::Yes) => {}
    }
    match type_.as_it_stands() {
        ValueForm::FunctionType(closure) => {
            let telescope = check.telescope_of(closure)?;
            // A kind not stated is read off the function type.
            match check.telescope_kind(&telescope) {
                Ok(Kind::Runs) => laid_scalar(
                    check,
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
        ValueForm::TupleType(closure) => {
            let telescope = check.telescope_of(closure)?;
            laid_record(check, words, telescope, None, laying)
        }
        ValueForm::Rigid(rigid) => laid_former(check, words, type_, rigid, laying),
        ValueForm::Sort(..)
        | ValueForm::Constructed(_)
        | ValueForm::Function(_)
        | ValueForm::Tuple(_)
        | ValueForm::Local(_)
        | ValueForm::Unknown(_)
        | ValueForm::Neutral(_)
        | ValueForm::Suspended(_)
        | ValueForm::Over(_)
        | ValueForm::Literal(_) => Ok(stuck_on(laying, type_)),
    }
}

/// `count(lanes)` of a vector type at its weak head, the count of its
/// lanes as the library computes it, as a value; none for any other
/// type.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub fn lanes_counted(check: &mut Converting<'_, '_>, type_: Value) -> Result<Option<Value>, Wrong> {
    let Some((node, count)) = vector_former(check, type_)? else {
        return Ok(None);
    };
    let lanes = weak_argument(check, node, 2)?;
    let count = count_member(check, node, count)?;
    Ok(Some(check.applied_to(count, &[lanes])?))
}

/// The constructor of the lanes of a vector type whose count is
/// `wanted`, as a value; none where no constructor has that count,
/// and for a type that is no vector. Each constructor of the type of
/// `count`'s binder is counted by `count`. O(the constructors).
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub fn lanes_of_count(
    check: &mut Converting<'_, '_>,
    type_: Value,
    wanted: u64,
) -> Result<Option<Value>, Wrong> {
    let Some((node, count)) = vector_former(check, type_)? else {
        return Ok(None);
    };
    let count = count_member(check, node, count)?;
    let type_of_count = type_of_count(check, count)?;
    let Some(closure) = check
        .weak_head(type_of_count)?
        .as_it_stands()
        .function_type()
    else {
        return Ok(None);
    };
    let telescope = check.telescope_of(closure)?;
    let lanes_type = check.parameter(&telescope)?;
    let Some(lanes) = check
        .weak_head(lanes_type)?
        .as_it_stands()
        .member_applied(check.state().region())
    else {
        return Ok(None);
    };
    let mention = lanes.mention();
    let (writer, machine) = check.work_and_state();
    let constructors = machine.constructor_mentions(writer, mention).len();
    for number in ConstructorNumber::each(constructors) {
        let (writer, machine) = check.work_and_state();
        let value = machine.constructed(writer, lanes, number, Arguments::NONE)?;
        if counted(check, count, value)? == Some(wanted) {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

/// The former of a vector at the weak head of a type, with the member
/// `count` its row names.
fn vector_former(
    check: &mut Converting<'_, '_>,
    type_: Value,
) -> Result<Option<(RigidNode, luminus_terms::Target)>, Wrong> {
    let Some(node) = check
        .weak_head(type_)?
        .as_it_stands()
        .member_applied(check.state().region())
    else {
        return Ok(None);
    };
    Ok(match check.known_name(node.global()) {
        Some(Known::Former {
            table: Some(Table::Vector { count }),
            ..
        }) if node.given().count() == 3 => Some((node, count)),
        _ => None,
    })
}

/// The argument of a former at a place, at its weak head.
fn weak_argument(
    check: &mut Converting<'_, '_>,
    node: RigidNode,
    at: usize,
) -> Result<Value, Wrong> {
    let value = check.argument_at(node.given(), at as u32)?;
    check.weak_head(value)
}

/// `count` as the row of a vector former names it, read under the
/// reading of the former's mention.
fn count_member(
    check: &mut Converting<'_, '_>,
    node: RigidNode,
    count: luminus_terms::Target,
) -> Result<Value, Wrong> {
    let count = check.companion(node.global(), count)?;
    let mention = check.state_mut().unsited(count, node.mention().reading())?;
    let (writer, machine) = check.work_and_state();
    Ok(machine.member(writer, mention)?)
}

/// The type of the member `count` is, a function of the lanes.
fn type_of_count(check: &mut Converting<'_, '_>, count: Value) -> Result<Value, Wrong> {
    let Some(neutral) = count.as_it_stands().neutral() else {
        return Err(Wrong::malformed());
    };
    let Some(mention) = check.state().region()[neutral].head().definition() else {
        return Err(Wrong::malformed());
    };
    let (writer, machine) = check.work_and_state();
    Ok(machine.declared_type(writer, mention)?)
}

/// The count `count` computes of lanes, where it is a closed number.
fn counted(
    check: &mut Converting<'_, '_>,
    count: Value,
    lanes: Value,
) -> Result<Option<u64>, Wrong> {
    let counted = check.applied_to(count, &[lanes])?;
    Ok(match check.closed_integer(counted)? {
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
    check: &mut Converting<'_, '_>,
    node: RigidNode,
    count: luminus_terms::Target,
) -> Result<Result<VectorShape, Value>, Wrong> {
    let sign = weak_argument(check, node, 0)?;
    let width = weak_argument(check, node, 1)?;
    let lanes = weak_argument(check, node, 2)?;
    let (writer, machine) = check.work_and_state();
    let Some(sign) = machine
        .constructor_of(writer, sign)?
        .and_then(|node| luminus_values::enumerations::Sign::of_number(node.number()))
    else {
        return Ok(Err(sign));
    };
    let (writer, machine) = check.work_and_state();
    let Some(width) = machine
        .constructor_of(writer, width)?
        .and_then(|node| luminus_values::enumerations::Width::of_number(node.number()))
    else {
        return Ok(Err(width));
    };
    let count = count_member(check, node, count)?;
    let Some(count) = counted(check, count, lanes)? else {
        return Ok(Err(lanes));
    };
    Ok(Ok(VectorShape {
        signed: sign == luminus_values::enumerations::Sign::Signed,
        lane_bytes: u64::from(width.bits() / 8),
        count,
    }))
}

/// A layout stopped at a value that is not known: kept for whoever
/// asks what it waits on (`copies.rs`, `has_layout`).
pub(crate) fn stuck_on(laying: &mut Laying, value: Value) -> Option<Laid> {
    if let Some(stuck) = &mut laying.stuck {
        stuck.at.push(value);
    }
    None
}

/// The layout of a former applied to its arguments.
fn laid_former(
    check: &mut Converting<'_, '_>,
    words: Words,
    type_: Value,
    rigid: Rigid,
    laying: &mut Laying,
) -> Result<Option<Laid>, Wrong> {
    let node = check.state().region()[rigid];
    let global = node.global();
    let given = node.given();
    let argument = |check: &Converting<'_, '_>, at: u32| {
        check
            .state()
            .region()
            .argument(given, at)
            .ok_or(Wrong::malformed())
    };
    match check.known_name(global) {
        Some(Known::FixedInteger { .. }) => {
            return match check.numeric(type_) {
                Ok(Numeric::Fixed {
                    signed: Some(signed),
                    bits: Some(bits),
                }) => {
                    let bytes = u64::from(bits / 8);
                    let c = CType::Number {
                        bytes: bytes as u8,
                        signed,
                    };
                    laid_scalar(
                        check,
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
                Ok(_) => Ok(stuck_on(laying, type_)),
            };
        }
        Some(Known::Former { table, .. }) => {
            let Some(table) = table else {
                return Ok(None);
            };
            return match (table, given.count()) {
                (Table::Byte, 0) => {
                    laid_scalar(check, words, ScalarKind::Byte {}, (1, 1), None, CType::Byte)
                        .map(Some)
                }
                (Table::Address, 1) => {
                    let niche = Niche {
                        offset: 0,
                        width: 8,
                        low: 1,
                        high: u128::from(u64::MAX),
                    };
                    laid_scalar(
                        check,
                        words,
                        ScalarKind::Address {},
                        (WORD, WORD),
                        Some(niche),
                        CType::Address,
                    )
                    .map(Some)
                }
                (Table::Array, 2) => {
                    let count = argument(check, 1)?;
                    let Some((false, magnitude)) = check.closed_integer(count)? else {
                        return Ok(stuck_on(laying, count));
                    };
                    let Some(count_word) = natural::to_word(&magnitude) else {
                        return Ok(None);
                    };
                    let Some(element) = check.laid(words, argument(check, 0)?, laying)? else {
                        return Ok(None);
                    };
                    let Some(size) = element.size.checked_mul(count_word) else {
                        return Ok(None);
                    };
                    let value = laid_node(
                        check,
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
                    let Some(inner) = check.laid(words, argument(check, 0)?, laying)? else {
                        return Ok(None);
                    };
                    let value =
                        laid_node(check, words, LayoutNode::Unaligned { inner: inner.value })?;
                    Ok(Some(Laid {
                        value,
                        size: inner.size,
                        align: 1,
                        niche: inner.niche,
                        c: inner.c.map(|inner| CType::Unaligned(Box::new(inner))),
                    }))
                }
                (Table::Float, 1) => {
                    let precision = check.weak_head(argument(check, 0)?)?;
                    let (writer, machine) = check.work_and_state();
                    let read = machine.constructor_of(writer, precision)?;
                    let Some(precision) = read.and_then(|node| {
                        luminus_values::enumerations::Precision::of_number(node.number())
                    }) else {
                        return Ok(stuck_on(laying, precision));
                    };
                    let bytes = precision.bytes();
                    let c = CType::Float { bytes: bytes as u8 };
                    laid_scalar(
                        check,
                        words,
                        ScalarKind::Number { signed: false },
                        (bytes, bytes),
                        None,
                        c,
                    )
                    .map(Some)
                }
                (Table::Vector { count }, 3) => {
                    let shape = match vector_shape(check, node, count)? {
                        Ok(shape) => shape,
                        Err(stuck) => return Ok(stuck_on(laying, stuck)),
                    };
                    // The unsigned number its bytes spell, as a
                    // float is, at the lesser of its size and 16.
                    let size = shape.lane_bytes * shape.count;
                    let c = CType::Vector {
                        lane_bytes: shape.lane_bytes as u8,
                        count: shape.count,
                        signed: shape.signed,
                    };
                    laid_scalar(
                        check,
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
    if !{
        let (writer, machine) = check.work_and_state();
        machine.declaration(writer, global)
    }
    .and_then(Declaration::former)
    .is_some()
    {
        // A declared type the table does not hold.
        return Ok(None);
    }
    laying.in_work.push(global);
    let laid = laid_type(check, words, node, laying);
    laying.in_work.pop();
    laid
}

/// The layout of a `type` at its arguments.
fn laid_type(
    check: &mut Converting<'_, '_>,
    words: Words,
    node: RigidNode,
    laying: &mut Laying,
) -> Result<Option<Laid>, Wrong> {
    let global = node.global();
    let (writer, machine) = check.work_and_state();
    let constructors = machine.constructor_mentions(writer, node.mention());
    let declared = declared_former(check, global)?;
    // Whether some layout holds wherever the type is used asks no
    // decision of what waits: a constructor whose building waits on a
    // variable may be built there, and is laid out (`copies.rs`,
    // `has_layout`).
    let waiting = match laying.stuck {
        Some(_) => Waiting::MayBeBuilt,
        None => Waiting::Waits,
    };
    let laid = match check.constructors_laid(node, waiting) {
        Ok(laid) => laid,
        Err(Refusal::Stuck(_)) => return Ok(None),
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
    };
    let needs_tag = match laid {
        None => {
            if laying.stuck.is_some() {
                let (writer, machine) = check.work_and_state();
                let type_ = machine.member_at(writer, node)?;
                stuck_on(laying, type_);
            }
            return Ok(None);
        }
        Some(ConstructorsLaid::Empty) => return laid_empty(check, words, false).map(Some),
        Some(ConstructorsLaid::Alone(alone)) => {
            return laid_constructor_record(check, words, node, declared, alone, laying);
        }
        Some(ConstructorsLaid::Untagged(_)) => false,
        Some(ConstructorsLaid::Tagged) => true,
    };
    let mut records = Vec::with_capacity(constructors.len());
    for number in 0..constructors.len() {
        match laid_constructor_record(check, words, node, declared, number, laying)? {
            Some(record) => records.push(record),
            None => return Ok(None),
        }
    }
    let (writer, machine) = check.work_and_state();
    let tag = match machine.declaration(writer, global) {
        Some(Declaration::Former { tag, .. }) => tag.map(luminus_terms::TagWidth::bytes),
        _ => None,
    };
    laid_choices(check, words, &records, needs_tag, tag)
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
    // tidy(ends): a layout, a tree it owns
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

/// What of `layout.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait LayoutForRules<'s> {
    /// `Layout`, the kind of a scalar, its flag and the `Natural`, read
    /// off the type of `layout` and the fields of `.Scalar`, which
    /// `known.rs` checked.
    fn layout_words(&mut self, call: RigidNode) -> Result<Option<Words>, Wrong>;
    /// The layout of a type, with its size, alignment and niche; none
    /// where it is stuck. `laying` holds the `type`s whose layout asks
    /// this one, and what it stopped at where that is kept.
    fn laid(
        &mut self,
        words: Words,
        type_: Value,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong>;
}

impl<'s> LayoutForRules<'s> for Converting<'_, 's> {
    fn layout_words(&mut self, call: RigidNode) -> Result<Option<Words>, Wrong> {
        let (writer, machine) = self.work_and_state();
        let declared = machine.declared_type(writer, call.mention())?;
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
        let kind = field_former(self, layout, shaped(shapes, LayoutField::Scalar))?;
        let natural = field_former(self, layout, shaped(shapes, LayoutField::Number))?;
        let (Some(kind), Some(natural)) = (kind, natural) else {
            return Ok(None);
        };
        let shapes = ScalarKind::<Value>::SHAPES;
        let Some(flag) = field_former(self, kind, shaped(shapes, ScalarField::Flag))? else {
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

    fn laid(
        &mut self,
        words: Words,
        type_: Value,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        self.nested(|check| laid_here(check, words, type_, laying))
    }
}
