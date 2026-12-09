//! The leaves of a value of a variant a row or the program builds: a
//! constructor and the leaves of its record laid at the variant's shape
//! (`laid.rs`), the tag or the number of the niche written, and every
//! slot the constructor does not write undefined; or two constructors
//! and a condition, chosen leaf by leaf where they differ. And the bits
//! of a number the copies write, at the integer it stands for.
//!
//! Time: O(the leaves of the variant). Space: its leaves.

use crate::code::BlockWriter;
use crate::code::function::Value;
use crate::code::{MachineType, Width};
use crate::lower::laid::{Kind, Laid, Laids, Shaped};
use crate::lower::not_lowered::NotLowered;
use luminus_structures::Id;

/// What a row gives: the leaves of its result, or a value of a variant,
/// which the body lays as the variant's layout says (`laid.rs`).
pub(super) enum Given {
    Leaves(Vec<Id<Value>>),
    /// One constructor.
    Built(Built),
    /// The constructor `chosen` where `condition` holds, else `other`.
    Chosen {
        condition: Id<Value>,
        chosen: Built,
        other: Built,
    },
    /// A record, each field one of the others.
    Fields(Vec<Given>),
}

/// A constructor of a variant and the leaves of its record.
pub(super) struct Built {
    pub(super) constructor: usize,
    pub(super) leaves: Vec<Id<Value>>,
}

/// A leaf of a variant: the value a constructor writes there, none
/// where it writes none, and its type.
type Placed = (Option<Id<Value>>, MachineType);

/// The leaves of a variant of a constructor and its record's leaves,
/// each with its type: the tag, or the number of the niche, and none
/// for a slot the constructor does not write.
///
/// # Errors
///
/// A layout of no variant, a constructor it does not have, or leaves of
/// the record of other types than its own.
fn variant_leaves(
    writer: &mut BlockWriter<'_, '_>,
    shaped: &Laid,
    built: &Built,
) -> Result<Vec<Placed>, &'static str> {
    let Shaped::Variant { kind, constructors } = &shaped.shape else {
        return Err("a constructor of no variant");
    };
    let slots = &constructors
        .get(built.constructor)
        .ok_or("a constructor its type does not have")?
        .slots;
    if slots.len() != built.leaves.len() {
        return Err("a record of other leaves than its constructor's");
    }
    let mut leaves: Vec<Placed> = shaped
        .leaves
        .iter()
        .map(|&machine_type| (None, machine_type))
        .collect();
    for (&slot, &leaf) in slots.iter().zip(&built.leaves) {
        if writer.machine_type(leaf) != leaves[slot].1 {
            return Err("a record of other leaves than its constructor's");
        }
        leaves[slot].0 = Some(leaf);
    }
    let constructor = built.constructor;
    let numbered = match *kind {
        Kind::Tagged => Some((0, constructor as u128)),
        Kind::Niche { leaf, held, low } if constructor != held => {
            let other = if constructor < held {
                constructor
            } else {
                constructor - 1
            };
            Some((leaf, low + other as u128))
        }
        Kind::Niche { .. } | Kind::Untagged => None,
    };
    if let Some((leaf, number)) = numbered {
        let machine_type = leaves[leaf].1;
        let bits = number_bits(number, machine_type)
            .map_err(|_| "a number of a constructor past its leaf")?;
        leaves[leaf].0 = Some(writer.constant(machine_type, bits));
    }
    Ok(leaves)
}

/// The leaves of what a row gives, at the shape of its result: its own,
/// of the types of the shape; or a variant's, chosen leaf by leaf
/// between two constructors where they differ.
///
/// # Errors
///
/// Leaves of other types than the shape's, or a variant of a result
/// that is none.
pub(super) fn given_leaves(
    writer: &mut BlockWriter<'_, '_>,
    laids: &Laids,
    laid: Option<Id<Laid>>,
    given: Given,
) -> Result<Vec<Id<Value>>, &'static str> {
    let fault = "an instruction that gives other than its result";
    let shaped = laid.map(|laid| laids.get(laid));
    let Given::Fields(fields) = given else {
        return field_leaves(writer, shaped, given);
    };
    // A record: the leaves of each field, at its shape, in the order of
    // the fields, which is that of their leaves.
    let shaped = shaped.ok_or(fault)?;
    let Shaped::Record(parts) = &shaped.shape else {
        return Err(fault);
    };
    // A row gives the fields in the program, which the fields of no
    // byte of the layout leave in order.
    let present: Vec<_> = parts.iter().flatten().collect();
    let pairs: Vec<_> = if parts.len() == fields.len() {
        parts
            .iter()
            .map(|part| part.as_ref().map(|part| laids.get(part.laid)))
            .zip(fields)
            .collect()
    } else if present.len() == fields.len() {
        present
            .into_iter()
            .map(|part| Some(laids.get(part.laid)))
            .zip(fields)
            .collect()
    } else {
        return Err(fault);
    };
    let mut leaves = Vec::with_capacity(shaped.leaves.len());
    for (part, field) in pairs {
        leaves.extend(field_leaves(writer, part, field)?);
    }
    let given_back = leaves.iter().map(|&leaf| writer.machine_type(leaf));
    if !given_back.eq(shaped.leaves.iter().copied()) {
        return Err(fault);
    }
    Ok(leaves)
}

/// The leaves of one value a row gives at its shape, none where it has
/// no byte: its own leaves, or a variant's.
pub(super) fn field_leaves(
    writer: &mut BlockWriter<'_, '_>,
    shaped: Option<&Laid>,
    given: Given,
) -> Result<Vec<Id<Value>>, &'static str> {
    let fault = "an instruction that gives other than its result";
    // A value of no byte is nothing, whatever a row gives: as a decision
    // the program computes where it is compiled, whose type has one
    // constructor that can be built, and that one of no field
    // (`language/compilation.md`, Layout).
    if shaped.is_none_or(|shaped| shaped.leaves.is_empty())
        && !matches!(given, Given::Leaves(ref leaves) if !leaves.is_empty())
    {
        return Ok(Vec::new());
    }
    let (condition, chosen, other) = match given {
        Given::Fields(_) => return Err("a record inside a record a row gives"),
        Given::Leaves(leaves) => {
            let expected = shaped.map_or(&[][..], |shaped| &shaped.leaves[..]);
            let given_back = leaves.iter().map(|&leaf| writer.machine_type(leaf));
            if !given_back.eq(expected.iter().copied()) {
                return Err(fault);
            }
            return Ok(leaves);
        }
        Given::Built(built) => {
            let leaves = variant_leaves(writer, shaped.ok_or(fault)?, &built)?;
            return Ok(leaves
                .into_iter()
                .map(|(leaf, machine_type)| leaf.unwrap_or_else(|| writer.undefined(machine_type)))
                .collect());
        }
        Given::Chosen {
            condition,
            chosen,
            other,
        } => (condition, chosen, other),
    };
    let shaped = shaped.ok_or(fault)?;
    let chosen = variant_leaves(writer, shaped, &chosen)?;
    let other = variant_leaves(writer, shaped, &other)?;
    Ok(chosen
        .into_iter()
        .zip(other)
        .map(
            |((chosen, machine_type), (other, _))| match (chosen, other) {
                (Some(chosen), Some(other)) if chosen != other => {
                    writer.choose(condition, chosen, other)
                }
                (Some(leaf), _) | (None, Some(leaf)) => leaf,
                (None, None) => writer.undefined(machine_type),
            },
        )
        .collect())
}

/// A number of a tag or a niche at its integer type, modulo its width.
pub(super) fn number_bits(number: u128, machine_type: MachineType) -> Result<u64, NotLowered> {
    let width = match machine_type {
        // The number of an address of no object, which a niche holds.
        MachineType::Address => Width::Bits64,
        MachineType::Integer(_)
        | MachineType::Byte
        | MachineType::Float(_)
        | MachineType::Vector { .. }
        | MachineType::Code
        | MachineType::Condition => integer_width(machine_type)?,
    };
    let cut = number & u128::from(width.highest());
    u64::try_from(cut).map_err(|_| NotLowered::Fault("a number past its width"))
}

/// The width of an integer type, and of a byte.
pub(super) fn integer_width(machine_type: MachineType) -> Result<Width, NotLowered> {
    match machine_type {
        MachineType::Integer(width) => Ok(width),
        MachineType::Byte => Ok(Width::Bits8),
        MachineType::Float(_)
        | MachineType::Vector { .. }
        | MachineType::Address
        | MachineType::Code
        | MachineType::Condition => Err(NotLowered::Fault("a number at a leaf of no width")),
    }
}

/// A count the copies write as a magnitude.
pub(super) fn number_of(words: &[u32]) -> Result<u64, NotLowered> {
    match words {
        [] => Ok(0),
        [low] => Ok(u64::from(*low)),
        [low, high] => Ok(u64::from(*low) | (u64::from(*high) << 32)),
        _ => Err(NotLowered::Fault("a count past 64 bits")),
    }
}

/// The bits of a number at an integer type, two's complement where it is
/// negative.
pub(super) fn bits(
    words: &[u32],
    negative: bool,
    machine_type: MachineType,
) -> Result<u64, NotLowered> {
    let width = integer_width(machine_type)?;
    let magnitude = match words {
        [] => 0,
        [low] => u64::from(*low),
        [low, high] => u64::from(*low) | (u64::from(*high) << 32),
        _ => return Err(NotLowered::Fault("a number past 64 bits")),
    };
    let bits = if negative {
        magnitude.wrapping_neg()
    } else {
        magnitude
    };
    Ok(bits & width.highest())
}
