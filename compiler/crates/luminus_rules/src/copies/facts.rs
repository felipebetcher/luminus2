//! What a proof in scope says of values that run, written where it comes
//! into scope (`language/compilation.md`, Values): an `Assume` of the
//! copies for each fact a proposition states of numbers with no sign
//! that run (`scratchpad/backend/facts.md`, part 2).
//!
//! **What is read.** The proposition is read by the rules of arithmetic
//! that the checker reads a hypothesis by (`luminus_rules_conversion`,
//! `reader.rs`, and `relation`), and a fact is kept where each number it
//! names is `natural` of a value that runs: a binder of the copy in a
//! slot, or a field in the program of one, read through its fields
//! (`operand`). A fact `a·x + b >= 0` of one number is a least or a most
//! value; `y <= x` and `y < x` of two of one width are an order; a
//! difference of one number with a number, or of two, is one; an
//! equation of a number with `power_of_two` of anything says it is a
//! power of two. Any other fact is kept by nobody, and a number of a
//! fact past the width of its value is no fact: one that always holds
//! says nothing, and one that never holds stands on a path that does not
//! run.
//!
//! **Where.** At the entry of a copy and of a function written in a body,
//! of the binders' types; where a sequence binds a proof; where a value in
//! a slot is opened, of the types of its fields not in the program; at a
//! label, of its parameters'. Never at the entry of a symbol: what calls
//! it from outside proves nothing.
//!
//! Time: the reading of the proposition, and for each number a fact
//! names its path of fields, a telescope step each. Space: the nodes
//! written.

use super::fields::fields_held;
use super::writing::Writing;
use crate::value::Value;
use luminus_copies::{Fact, Node};
use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_conversion::arithmetic::numbers::Numeric;
use luminus_rules_conversion::arithmetic::propositions::Relation;
use luminus_rules_conversion::arithmetic::reader::StandsFor;
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::EquationForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::PropositionsForRules;
use luminus_rules_conversion::rules_only::WorkForRules;
use luminus_rules_typing::layer::Typing;
use luminus_structures::{Id, Integer};
use luminus_terms::{Known, Operation};
use luminus_values::value::Elimination;

/// A number that runs, as the copies read it, and the bits of its width.
type Operand = (Id<Node>, u32);

/// The statements that say what a proof of `proposition` says of
/// numbers that run, where the proof comes into scope.
pub(super) fn assumed(
    check: &mut Typing<'_, '_>,
    writing: &mut Writing,
    proposition: Value,
) -> Rule<Vec<Id<Node>>> {
    // A value not in the program that is no proof says nothing.
    if !check.converting().is_proposition(proposition)? {
        return Ok(Vec::new());
    }
    let mut facts: Vec<(Fact, Vec<Id<Node>>)> = Vec::new();
    if let Some(related) = check.converting().relation(proposition)? {
        let equal = matches!(related.relation, Relation::Equal | Relation::NotDiffer);
        let sides = [(related.left, related.right), (related.right, related.left)];
        for (side, other) in sides {
            if equal
                && power_of_two(check, other)?
                && let Some((node, _)) = number(check, writing, side, related.of)?
            {
                facts.push((Fact::PowerOfTwo, vec![node]));
                break;
            }
        }
        // Of two integers of a fixed type, which `read_fact` reads
        // only through `natural`.
        if related.relation == Relation::Differ
            && let Some(left) = fixed_operand(check, writing, related.left, related.of)?
            && let Some(right) = fixed_operand(check, writing, related.right, related.of)?
        {
            facts.push((Fact::Differ, vec![left.0, right.0]));
        }
    }
    if let Some(reading) = check.converting().read_fact(proposition)? {
        let mut numbers = Vec::with_capacity(reading.unknowns.len());
        for stands in &reading.unknowns {
            // An unknown of the integers or of a fraction, or made by
            // the reading, is the number of nothing that runs.
            numbers.push(match *stands {
                StandsFor::Natural(atom) => natural_operand(check, writing, atom)?,
                StandsFor::Above(_)
                | StandsFor::Below(_)
                | StandsFor::Made
                | StandsFor::Fraction(_)
                | StandsFor::Product(_) => None,
            });
        }
        for (at, form) in reading.problem.facts.iter().enumerate() {
            if reading.problem.is_strict(at) {
                continue;
            }
            if let Some(fact) = at_least_zero(form, &numbers, writing) {
                facts.push(fact);
            }
        }
        for form in &reading.problem.differences {
            if let Some(fact) = not_zero(form, &numbers, writing) {
                facts.push(fact);
            }
        }
    }
    Ok(facts
        .into_iter()
        .map(|(fact, values)| {
            let values = writing.copies.list(&values);
            writing.copies.node(Node::Assume { fact, values })
        })
        .collect())
}

/// The statements that say what proofs of each of `propositions` say,
/// in order.
pub(super) fn assumed_of_each(
    check: &mut Typing<'_, '_>,
    writing: &mut Writing,
    propositions: &[Value],
) -> Rule<Vec<Id<Node>>> {
    let mut statements = Vec::new();
    for &proposition in propositions {
        statements.extend(assumed(check, writing, proposition)?);
    }
    Ok(statements)
}

/// The body of a function entered with these statements: the node of
/// the whole, and the node its body fills, one where there is none.
pub(super) fn entered(writing: &mut Writing, statements: Vec<Id<Node>>) -> (Id<Node>, Id<Node>) {
    let inside = writing.copies.reserve();
    if statements.is_empty() {
        return (inside, inside);
    }
    let statements = writing.copies.list(&statements);
    let whole = writing.copies.node(Node::Sequence {
        statements,
        result: inside,
    });
    (whole, inside)
}

/// Whether a value is a call of the member of the role
/// `power_of_two`, as it stands: its body is not opened, which would
/// leave a `match` on what it is given. O(1) past forcing it.
fn power_of_two(check: &mut Typing<'_, '_>, value: Value) -> Rule<bool> {
    let value = force(check, value)?;
    let Some(neutral) = value.as_it_stands_or_fault()?.neutral() else {
        return Ok(false);
    };
    let node = check.state().region()[neutral];
    if node
        .elimination()
        .and_then(Elimination::arguments)
        .is_none()
    {
        return Ok(false);
    }
    let global = match (node.head().definition(), node.head().member()) {
        (Some(mention), _) => mention.global(),
        (None, Some(rigid)) => check.state().region()[rigid].global(),
        (None, None) => return Ok(false),
    };
    Ok(matches!(
        check.converting().known_name(global),
        Some(Known::Operation {
            operation: Operation::PowerOfTwo { .. },
            ..
        })
    ))
}

/// A side of an equation of type `of`: `natural` of a number that
/// runs, or a number that runs where `of` is its fixed type.
fn number(
    check: &mut Typing<'_, '_>,
    writing: &mut Writing,
    side: Value,
    of: Value,
) -> Rule<Option<Operand>> {
    if let Some(operand) = natural_operand(check, writing, side)? {
        return Ok(Some(operand));
    }
    fixed_operand(check, writing, side, of)
}

/// A number that runs, of `of`, an integer type with no sign.
fn fixed_operand(
    check: &mut Typing<'_, '_>,
    writing: &mut Writing,
    value: Value,
    of: Value,
) -> Rule<Option<Operand>> {
    let Numeric::Fixed {
        signed: Some(false),
        bits: Some(bits),
    } = check.converting().numeric(of)?
    else {
        return Ok(None);
    };
    Ok(operand(check, writing, value)?.map(|node| (node, bits)))
}

/// The number that runs a value `natural(x)` is the number of.
fn natural_operand(
    check: &mut Typing<'_, '_>,
    writing: &mut Writing,
    atom: Value,
) -> Rule<Option<Operand>> {
    let Some((of, Some(bits))) = check.converting().natural_read(atom)? else {
        return Ok(None);
    };
    Ok(operand(check, writing, of)?.map(|node| (node, bits)))
}

/// The node of a value that runs: a binder in a slot the code in work
/// reads, or a field in the program of one, read through each field.
/// None for any other value. O(the fields on its path, and those
/// before each).
// tidy(decides spine_step): the path of fields from a binder in a slot, which the node a fact
// names reads in the same order; any other elimination is no such path
fn operand(
    check: &mut Typing<'_, '_>,
    writing: &mut Writing,
    value: Value,
) -> Rule<Option<Id<Node>>> {
    let mut fields = Vec::new();
    let mut at = force(check, value)?;
    let slot = loop {
        let form = at.as_it_stands_or_fault()?;
        if let Some(local) = form.local() {
            match writing.slot_of(local) {
                Some(slot) if writing.reads(slot) => break slot,
                _ => return Ok(None),
            }
        }
        let Some(neutral) = form.neutral() else {
            return Ok(None);
        };
        let node = check.state().region()[neutral];
        let (Some(field), Some(of)) = (
            node.elimination().and_then(Elimination::projection),
            node.eliminated(),
        ) else {
            return Ok(None);
        };
        fields.push(field);
        at = of;
    };
    let mut type_ = writing.slot_type(slot);
    let mut read = writing.copies.node(Node::Local(slot));
    for &field in fields.iter().rev() {
        let count = field as usize + 1;
        let Some(held) = fields_held(check, type_, None, None, count)? else {
            return Ok(None);
        };
        let Some(&(Some(Held::Linear | Held::Free), field_type)) = held.last() else {
            return Ok(None);
        };
        type_ = field_type;
        read = writing.copies.node(Node::Field { value: read, field });
    }
    Ok(Some(read))
}

/// A value forced, as the machine gives it.
fn force(check: &mut Typing<'_, '_>, value: Value) -> Rule<Value> {
    let mut converting = check.converting();
    let (writer, machine) = converting.work_and_state();
    Ok(machine.force(writer, value)?)
}

/// `a·x + b >= 0` of one number that runs, or `x - y + b >= 0` of two of
/// one width with `b` zero or minus one, as a fact; none where it always
/// holds or never does.
fn at_least_zero(
    form: &luminus_terms::arithmetic::Form,
    numbers: &[Option<Operand>],
    writing: &mut Writing,
) -> Option<(Fact, Vec<Id<Node>>)> {
    let constant = exact(&form.constant)?;
    match form.terms[..] {
        [(unknown, ref coefficient)] => {
            let (node, bits) = (*numbers.get(unknown as usize)?)?;
            let a = exact(coefficient)?;
            let top = 1i128 << bits;
            if a > 0 {
                // x >= ceil(-b / a).
                let least = (-constant).div_euclid(a) + i128::from((-constant).rem_euclid(a) != 0);
                (least > 0 && least < top)
                    .then(|| (Fact::AtLeast(magnitude(writing, least)), vec![node]))
            } else if a < 0 {
                // x <= floor(b / -a).
                let most = constant.div_euclid(-a);
                (most >= 0 && most < top - 1)
                    .then(|| (Fact::AtMost(magnitude(writing, most)), vec![node]))
            } else {
                None
            }
        }
        [(first, ref one), (second, ref other)] => {
            // `more - less + b >= 0`.
            let (more, less) = match (exact(one)?, exact(other)?) {
                (1, -1) => (first, second),
                (-1, 1) => (second, first),
                _ => return None,
            };
            let (more, more_bits) = (*numbers.get(more as usize)?)?;
            let (less, less_bits) = (*numbers.get(less as usize)?)?;
            if more_bits != less_bits {
                return None;
            }
            match constant {
                0 => Some((Fact::NoMoreThan, vec![less, more])),
                -1 => Some((Fact::Below, vec![less, more])),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `a·x + b != 0` of one number that runs, where `-b / a` is a number of
/// its width, or `x - y != 0` of two of one width, as a fact.
fn not_zero(
    form: &luminus_terms::arithmetic::Form,
    numbers: &[Option<Operand>],
    writing: &mut Writing,
) -> Option<(Fact, Vec<Id<Node>>)> {
    let constant = exact(&form.constant)?;
    match form.terms[..] {
        [(unknown, ref coefficient)] => {
            let (node, bits) = (*numbers.get(unknown as usize)?)?;
            let a = exact(coefficient)?;
            if a == 0 || (-constant).rem_euclid(a) != 0 {
                return None;
            }
            let not = (-constant).div_euclid(a);
            (not >= 0 && not < 1i128 << bits)
                .then(|| (Fact::Not(magnitude(writing, not)), vec![node]))
        }
        [(first, ref one), (second, ref other)] if constant == 0 => {
            if !matches!((exact(one)?, exact(other)?), (1, -1) | (-1, 1)) {
                return None;
            }
            let (first, first_bits) = (*numbers.get(first as usize)?)?;
            let (second, second_bits) = (*numbers.get(second as usize)?)?;
            (first_bits == second_bits).then(|| (Fact::Differ, vec![first, second]))
        }
        _ => None,
    }
}

/// An integer as it is, where it is within 2^100 of zero: every number a
/// fact keeps is below 2^64. O(its words).
fn exact(value: &Integer) -> Option<i128> {
    let (negative, words) = value.parts();
    let mut number: i128 = 0;
    for &word in words.iter().rev() {
        number = (number << 32) | i128::from(word);
        if number >= 1 << 100 {
            return None;
        }
    }
    Some(if negative { -number } else { number })
}

/// The magnitude of a number at or above zero and below 2^64.
fn magnitude(writing: &mut Writing, number: i128) -> luminus_copies::Magnitude {
    let number = number as u64;
    let words = [number as u32, (number >> 32) as u32];
    let length = words
        .iter()
        .rposition(|&word| word != 0)
        .map_or(0, |last| last + 1);
    writing.copies.magnitude(&words[..length])
}
