//! A record and the records of several constructors, laid out
//! (`language/memory.md`, Layout; `layout.rs`, the rule): each field at
//! the next offset its alignment divides, a field held at `ghost` or
//! `tracked` erased; several constructors with no tag, in the niche
//! shape, or in the tag shape.
//!
//! The niche of a layout is the values one scalar in it cannot hold, at
//! its offset: an address cannot be zero, a tag past the last
//! constructor is none, and an unsigned field of a record, a constructor
//! or a tuple holds only the values the facts among its fields leave.
//! Each erased field is read once by decided arithmetic (`read_fact`).
//!
//! **What a fact is read from** (`language/compilation.md`, Layout). A
//! type has one layout under every equation a proof gives, so a fact is
//! read as the declaration of its type writes it. For the fields of a
//! constructor the walk is handed two telescopes of them: one at the
//! arguments of the type, which lays out the fields, and one at the
//! declaration (`as_declared`), with the arguments of the `Type` binders
//! and of the keys put in and every other binder a variable, which gives
//! the facts. A key's argument that is not closed leaves the type stuck.
//! What the declaration writes itself, a closed number, is read as
//! written. A tuple type has no declaration: a comparison written in it
//! bounds nothing, and a ghost field of a declared type bounds a field
//! beside it where that type is handed the field, read at the type's
//! declaration with the fields beside put in: a type of one constructor
//! by the types of its fields, as a constructor's facts are
//! (`tuple_facts`).
//!
//! A fact or a difference of one unknown,
//! `natural` of an unsigned field, bounds that field or puts a value out,
//! and an `Equal` or its negation at the field's own type with a literal
//! is the same comparison through the view (`relation`). The values
//! left are an interval less some points (`Values`), and the niche leaves
//! out the longest run of the others, around the end where it must. A
//! fact the reading cannot read, as one that holds an unknown of the run,
//! leaves the layout stuck. A record takes the niche of its field that
//! leaves out the most values, the first of equals.
//!
//! Time: O(the fields of the record), each laid out once, and each
//! erased field read once by decided arithmetic; the run left out is
//! found in O(k log k) for `k` values put out. Space: one value for each
//! node.
//!
//! tidy(as_it_stands): the layout of a type, which is stuck where a part is not known yet and is
//! read where a comparison opens it: a step of a comparison or of a decider's reading: an unknown
//! it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation answers
//! blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::layout::LayoutForRules;
use luminus_rules_conversion::checked::ComputedArgument;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::EquationForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::PropositionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_structures::Integer;
use luminus_terms::arithmetic::Form;
use luminus_terms::{Class, Declaration, Known, Table};
use luminus_values::value::ValueForm;

use crate::layout::{Laid, Laying, Words, laid_empty, laid_node, laid_number, stuck_on};
use crate::layout_node::LayoutNode;
use luminus_copies::{FieldAt, Layout, Shape};
use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::arithmetic::numbers::Numeric;
use luminus_rules_conversion::arithmetic::propositions::Relation;
use luminus_rules_conversion::arithmetic::reader::StandsFor;
use luminus_rules_conversion::class::Answer;
use luminus_rules_conversion::layer::{Aside, Converting};
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::WorkForRules;
use luminus_rules_conversion::telescope::Telescope;
use luminus_structures::Id;
use luminus_values::value::{Global, Local, RigidNode, Value};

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

/// The values a scalar of `width` bytes at `offset` holds: from `low` to
/// `high`, around the end where `high` is below `low`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Niche {
    pub(crate) offset: u64,
    pub(crate) width: u32,
    pub(crate) low: u128,
    pub(crate) high: u128,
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

/// The records of several constructors: with no tag, in the niche
/// shape, or in the tag shape.
pub(crate) fn laid_choices(
    check: &mut Converting<'_, '_>,
    (words, laying): (Words, &mut Laying),
    records: &[Laid],
    needs_tag: bool,
    stated: Option<u8>,
) -> Result<Option<Laid>, Wrong> {
    let align = records.iter().map(|record| record.align).max().unwrap_or(1);
    let largest = records.iter().map(|record| record.size).max().unwrap_or(0);
    let mut chain = laid_node(
        check,
        words,
        LayoutNode::Last {
            record: records[records.len() - 1].value,
        },
    )?;
    for record in records[..records.len() - 1].iter().rev() {
        chain = laid_node(
            check,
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
            size: laid_number(check, words, u128::from(size))?,
            align: laid_number(check, words, u128::from(align))?,
        };
        let value = laid_node(check, words, node)?;
        let layout = written_records(records).and_then(|records| {
            laying.write(Shape::Untagged {
                records: &records,
                size,
                align,
            })
        });
        return Ok(Some(Laid {
            value,
            size,
            align,
            niche: None,
            layout,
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
            held: laid_number(check, words, held as u128)?,
            at: laid_number(check, words, u128::from(niche.offset))?,
            width: laid_number(check, words, u128::from(niche.width))?,
            low: laid_number(check, words, low)?,
            size: laid_number(check, words, u128::from(size))?,
            align: laid_number(check, words, u128::from(align))?,
        };
        let value = laid_node(check, words, node)?;
        let layout = written_records(records).and_then(|records| {
            laying.write(Shape::Niche {
                records: &records,
                held: held as u32,
                at: niche.offset,
                width: niche.width as u8,
                low,
                size,
                align,
            })
        });
        return Ok(Some(Laid {
            value,
            size,
            align,
            niche: Some(Niche { low, ..niche }),
            layout,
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
        tag: laid_number(check, words, u128::from(tag))?,
        start: laid_number(check, words, u128::from(start))?,
        size: laid_number(check, words, u128::from(size))?,
        align: laid_number(check, words, u128::from(align))?,
    };
    let value = laid_node(check, words, node)?;
    let layout = written_records(records).and_then(|records| {
        laying.write(Shape::Tagged {
            records: &records,
            tag: tag as u8,
            start,
            size,
            align,
        })
    });
    Ok(Some(Laid {
        value,
        size,
        align,
        layout,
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
    check: &mut Converting<'_, '_>,
    type_: Value,
    in_work: &[Global],
) -> Result<bool, Wrong> {
    let mut work = vec![type_];
    while let Some(at) = work.pop() {
        check.state_mut().step()?;
        match check.weak_head(at)?.as_it_stands() {
            ValueForm::Rigid(rigid) => {
                let node = check.state().region()[rigid];
                let global = node.global();
                if in_work
                    .iter()
                    .any(|&outer| check.state_mut().same_global(outer, global))
                {
                    return Ok(true);
                }
                if matches!(
                    check.known_name(global),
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
                        check
                            .state()
                            .region()
                            .argument(given, position)
                            .ok_or(Wrong::malformed())?,
                    );
                }
            }
            ValueForm::TupleType(closure) => {
                let mut telescope = check.telescope_of(closure)?;
                work.extend(
                    check
                        .open_binders(&mut telescope)?
                        .into_iter()
                        .map(|(type_, _)| type_),
                );
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => {}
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
    check: &mut Converting<'_, '_>,
    fact: Value,
    variables: &[Local],
    values: &mut [Option<Values>],
) -> Result<bool, Wrong> {
    let field_of = |check: &mut Converting<'_, '_>, side: Value| -> Result<_, Wrong> {
        let (writer, machine) = check.work_and_state();
        let side = machine.force(writer, side)?;
        Ok(variables
            .iter()
            .position(|&variable| Value::from(variable) == side))
    };
    if let Some(relation) = check.relation(fact)? {
        let sides = [
            (relation.left, relation.right),
            (relation.right, relation.left),
        ];
        for (field, other) in sides {
            let (Some(field), Some(number)) = (field_of(check, field)?, word_number(check, other)?)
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
        // An equation of no field with a number, as one of `natural` of a
        // field, is read by decided arithmetic.
    }
    let Some(reading) = check.read_fact(fact)? else {
        return Ok(false);
    };
    // The field whose number each unknown is.
    let mut fields = Vec::with_capacity(reading.unknowns.len());
    for stands in &reading.unknowns {
        let mut found = None;
        if let StandsFor::Natural(atom) = stands {
            for (field, &variable) in variables.iter().enumerate() {
                if values[field].is_some() && check.reads_number_of(*atom, variable.into())? {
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
fn word_number(check: &mut Converting<'_, '_>, value: Value) -> Result<Option<i128>, Wrong> {
    let (writer, machine) = check.work_and_state();
    let Some(literal) = machine.force(writer, value)?.as_it_stands().literal() else {
        return Ok(None);
    };
    let Some((_, false, magnitude)) = check.state().region()[literal].word() else {
        return Ok(None);
    };
    let words = check.state().region().words(magnitude).to_vec();
    Ok(Some(saturated(&Integer::from_natural(&words))))
}

/// The `type` of a former with each binder of its type a variable:
/// its fields read as they are declared.
pub(crate) fn declared_former(
    check: &mut Converting<'_, '_>,
    global: Global,
) -> Result<RigidNode, Wrong> {
    let mention = check.state_mut().by_rule(global)?;
    let (writer, machine) = check.work_and_state();
    let declared = machine.declared_type(writer, mention)?;
    let arguments = match check.weak_head(declared)?.as_it_stands().function_type() {
        Some(closure) => {
            let mut telescope = check.telescope_of(closure)?;
            check.open_binders(&mut telescope)?;
            Some(check.given(&telescope))
        }
        None => None,
    };
    Ok(RigidNode::new(mention, arguments))
}

/// The declared type `node` at the arguments a fact is read at
/// (`language/compilation.md`, Layout): its declaration, with the
/// argument of each `Type` binder and each key put in
/// (`computed_argument`), and, in a tuple, an argument that is one of the
/// fields `beside` the fact; every other binder a new variable. A type
/// has one layout under every equation a proof gives, so no other value
/// written in the type is read. A key's argument that is not closed is
/// what the type is stuck on, as an array's count is: a copy closes a
/// key of its own, and any other value there a proof may make another.
/// O(the binders of the former, and each key's argument).
pub(crate) fn as_declared(
    check: &mut Converting<'_, '_>,
    node: RigidNode,
    beside: &[Local],
) -> Result<Result<RigidNode, Value>, Wrong> {
    let mention = node.mention();
    let (writer, machine) = check.work_and_state();
    let declared = machine.declared_type(writer, mention)?;
    let Some(closure) = check
        .weak_head(declared)?
        .as_it_stands_or_fault()?
        .function_type()
    else {
        return Ok(Ok(node));
    };
    let given = node.given();
    let mut telescope = check.telescope_of(closure)?;
    let mut position = 0;
    while telescope.given() < telescope.count() {
        let binder = check.next_binder(&telescope)?;
        let type_ = check.parameter(&telescope)?;
        let argument = check.state().region().argument(given, position);
        let put_in = match argument {
            Some(argument) => match check.computed_argument(None, &binder, type_)? {
                ComputedArgument::Closed if !check.is_closed(argument)? => {
                    return Ok(Err(argument));
                }
                ComputedArgument::Closed | ComputedArgument::UpToVariables => true,
                ComputedArgument::Held => {
                    let (writer, machine) = check.work_and_state();
                    let forced = machine.force(writer, argument)?;
                    beside.iter().any(|&field| Value::from(field) == forced)
                }
            },
            None => false,
        };
        match argument.filter(|_| put_in) {
            Some(argument) => check.give(&mut telescope, argument)?,
            None => {
                check.bind(&mut telescope)?;
            }
        }
        position += 1;
    }
    Ok(Ok(RigidNode::new(mention, Some(check.given(&telescope)))))
}

/// The facts a ghost field of a tuple states, whose type is `type_`: a
/// declared type read at its declaration (`as_declared`), the fields
/// before it `beside`; none for any other type, as a comparison written
/// in the tuple, which a proof of an equation may make another. A type
/// of one constructor states the types of its fields that are not in
/// the program, each read as a fact of a constructor is
/// (`laid_constructor_record`); a type of several, itself. Where the
/// type is not known yet, or the declared type is stuck, what it is
/// stuck on. O(the binders of the former and the fields of its
/// constructor).
fn tuple_facts(
    check: &mut Converting<'_, '_>,
    type_: Value,
    beside: &[Local],
) -> Result<Result<Vec<Value>, Value>, Wrong> {
    let head = check.weak_head(type_)?;
    if head.blocking() == luminus_values::value::Blocking::OnAnUnknown {
        return Ok(Err(head));
    }
    let Some(rigid) = head.as_it_stands_or_fault()?.rigid() else {
        return Ok(Ok(Vec::new()));
    };
    let node = check.state().region()[rigid];
    let (writer, machine) = check.work_and_state();
    if machine
        .declaration(writer, node.global())
        .and_then(Declaration::former)
        .is_none()
    {
        return Ok(Ok(Vec::new()));
    }
    let read = match as_declared(check, node, beside)? {
        Ok(read) => read,
        Err(stuck) => return Ok(Err(stuck)),
    };
    let (writer, machine) = check.work_and_state();
    let constructors = machine.constructor_mentions(writer, read.mention());
    let [constructor] = constructors[..] else {
        let (writer, machine) = check.work_and_state();
        return Ok(Ok(vec![machine.member_at(writer, read)?]));
    };
    let (Some(mut fields), _) = check.fields_of(read, constructor)? else {
        return Ok(Ok(Vec::new()));
    };
    let mut facts = Vec::new();
    while fields.given() < fields.count() {
        let field = check.parameter(&fields)?;
        match check.in_program(field)? {
            Some(Answer::No) => facts.push(field),
            Some(_) => {}
            None => return Ok(Err(field)),
        }
        check.bind(&mut fields)?;
    }
    Ok(Ok(facts))
}

/// The record of constructor `number` of a `type` at its arguments,
/// its fields erased as the `type` declares them (`declared`), and its
/// facts read at its declaration (`read`, `as_declared`).
pub(crate) fn laid_constructor_record(
    check: &mut Converting<'_, '_>,
    words: Words,
    (node, declared, read): (RigidNode, RigidNode, RigidNode),
    number: usize,
    laying: &mut Laying,
) -> Result<Option<Laid>, Wrong> {
    let (writer, machine) = check.work_and_state();
    let constructors = machine.constructor_mentions(writer, node.mention());
    let constructor = *constructors.get(number).ok_or(Wrong::malformed())?;
    let (Some(telescope), _) = check.fields_of(node, constructor)? else {
        return laid_empty(check, (words, laying), false).map(Some);
    };
    let (facts, _) = check.fields_of(read, constructor)?;
    let (writer, machine) = check.work_and_state();
    let generic = machine.constructor_mentions(writer, declared.mention());
    let generic = *generic.get(number).ok_or(Wrong::malformed())?;
    let (declared, _) = check.fields_of(declared, generic)?;
    laid_record(check, words, (telescope, declared, facts), laying)
}

/// The record of the fields of a telescope, each erased where it is
/// held at `ghost` or `tracked` or where its type is of such a class
/// in `declared`, the same fields as the `type` declares them. The facts
/// among the fields of a declared type are read off `facts`, its fields
/// at its declaration; those of a tuple, which has none, from its ghost
/// fields of a declared type (`tuple_facts`).
pub(crate) fn laid_record(
    check: &mut Converting<'_, '_>,
    words: Words,
    (mut telescope, mut declared, mut read): (Telescope, Option<Telescope>, Option<Telescope>),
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
        let binder = check.next_binder(&telescope)?;
        let type_ = check.parameter(&telescope)?;
        let stated = match &read {
            Some(read) => Some(check.parameter(read)?),
            None => None,
        };
        let class_type = match &declared {
            Some(declared) => check.parameter(declared)?,
            None => type_,
        };
        if declared.is_some() && holds_in_work(check, class_type, &laying.in_work)? {
            return Ok(None);
        }
        let held_erased = matches!(binder.mark, Some(Class::Ghost | Class::Tracked));
        let erased = held_erased
            || match check.in_program(class_type)? {
                Some(Answer::No) => true,
                Some(_) => false,
                // Whether the field is in the program waits on what
                // its type reads, as the class of a whole type does.
                None => return Ok(stuck_on(laying, class_type)),
            };
        if erased {
            fields.push(None);
            let fact = match (stated, &read) {
                (Some(stated), _) => Some(stated),
                (None, Some(_)) => None,
                (None, None) => match tuple_facts(check, type_, &variables)? {
                    Ok(stated) => {
                        facts.extend(stated);
                        None
                    }
                    Err(stuck) => return Ok(stuck_on(laying, stuck)),
                },
            };
            facts.extend(fact);
            unsigned.push(None);
        } else {
            match check.laid(words, type_, laying)? {
                Some(laid) => fields.push(Some(laid)),
                None => return Ok(None),
            }
            unsigned.push(match check.numeric(type_) {
                Ok(Numeric::Fixed {
                    signed: Some(false),
                    bits: Some(bits),
                }) => Some(bits / 8),
                _ => None,
            });
        }
        let variable = check.bind(&mut telescope)?;
        if let Some(declared) = declared.as_mut() {
            check.bind(declared)?;
        }
        // The facts of a declared type name its fields as its declaration
        // binds them.
        variables.push(match read.as_mut() {
            Some(read) => check.bind(read)?,
            None => variable,
        });
    }
    // The values of each unsigned field the facts among the fields
    // leave, read by decided arithmetic.
    if unsigned.iter().any(Option::is_some) {
        let mut values: Vec<Option<Values>> = unsigned
            .iter()
            .map(|width| width.map(Values::all))
            .collect();
        for fact in facts {
            if !narrowed(check, fact, &variables, &mut values)? {
                return Ok(stuck_on(laying, fact));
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
    let mut chain = laid_node(check, words, LayoutNode::End {})?;
    for (field, at) in fields.iter().zip(&offsets).rev() {
        chain = match field {
            Some(field) => {
                let at = laid_number(check, words, u128::from(*at))?;
                laid_node(
                    check,
                    words,
                    LayoutNode::Field {
                        offset: at,
                        layout: field.value,
                        rest: chain,
                    },
                )?
            }
            None => laid_node(check, words, LayoutNode::Erased { rest: chain })?,
        };
    }
    let size_value = laid_number(check, words, u128::from(size))?;
    let align_value = laid_number(check, words, u128::from(align))?;
    let value = laid_node(
        check,
        words,
        LayoutNode::Record {
            fields: chain,
            size: size_value,
            align: align_value,
        },
    )?;
    let mut written = Vec::with_capacity(fields.len());
    for (field, &offset) in fields.iter().zip(&offsets) {
        written.push(match field {
            Some(field) => field.layout.map(|layout| Some(FieldAt { offset, layout })),
            None => Some(None),
        });
    }
    let layout = written
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .and_then(|fields| {
            laying.write(Shape::Record {
                fields: &fields,
                size,
                align,
            })
        });
    Ok(Some(Laid {
        value,
        size,
        align,
        niche,
        layout,
    }))
}

/// The layout of each record, where each is written.
fn written_records(records: &[Laid]) -> Option<Vec<Id<Layout>>> {
    records.iter().map(|record| record.layout).collect()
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
