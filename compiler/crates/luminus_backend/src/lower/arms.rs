//! The arms of a `match` as every walk of one reads them, and the switch
//! that goes to them. Where the scrutinee is a call's result, the code
//! form continues the call in place, each return a jump to its arm
//! (`code/builder/in_place.rs`).
//!
//! Time: O(the arms and the constructors). Space: a block for each arm
//! taken.

use crate::code::function::Value;
use crate::code::{BlockWriter, MachineType, Reserved};
use crate::lower::built::number_bits;
use crate::lower::laid::Kind;
use crate::lower::not_lowered::NotLowered;
use luminus_copies::{Copies, List, Node};
use luminus_structures::Id;

/// An arm as a walk takes it apart: its constructor, none for every
/// other, its fields and its body, none for the rest of the sequence.
pub(super) type WrittenArm = (Option<u32>, List, Option<Id<Node>>);

/// The arms of a `match`, as written.
pub(super) fn arms(copies: &Copies, arms: List) -> Result<Vec<WrittenArm>, NotLowered> {
    let mut written = Vec::new();
    for &arm in copies.items(arms) {
        let Node::Arm {
            constructor,
            fields,
            body,
        } = copies.read(arm)
        else {
            return Err(NotLowered::Fault("a match of no arm"));
        };
        written.push((constructor, fields, Some(body)));
    }
    Ok(written)
}

/// The arm each constructor of `count` takes: its own, else the arm of
/// every other.
pub(super) fn arm_of(arms: &[WrittenArm], count: usize) -> Vec<Option<usize>> {
    (0..count)
        .map(|constructor| {
            let own = arms
                .iter()
                .position(|arm| arm.0 == u32::try_from(constructor).ok());
            own.or_else(|| arms.iter().position(|arm| arm.0.is_none()))
        })
        .collect()
}

/// The leaf a match of a variant reads and the number it holds for each
/// constructor, `u128::MAX` for the niche's held constructor, which holds
/// every other; none for a variant of no tag.
pub(super) fn numbers(kind: Kind, count: usize) -> Option<(usize, Vec<u128>)> {
    match kind {
        Kind::Tagged => Some((
            0,
            (0..count).map(|constructor| constructor as u128).collect(),
        )),
        Kind::Niche { leaf, held, low } => Some((
            leaf,
            (0..count)
                .map(|constructor| match constructor.cmp(&held) {
                    std::cmp::Ordering::Less => low + constructor as u128,
                    std::cmp::Ordering::Equal => u128::MAX,
                    std::cmp::Ordering::Greater => low + constructor as u128 - 1,
                })
                .collect(),
        )),
        Kind::Untagged => None,
    }
}

/// Ends the block of `writer` with the switch of a match on a variant of
/// `kind` whose leaves are `leaves`, each constructor to the arm
/// `arm_of` gives it: the block reserved for each of the `arms` taken.
/// The default is the arm of the niche's held constructor, which holds
/// every number but the others'. A tag holds the number of a constructor
/// and no other, and a constructor with no arm cannot be built
/// (`theory.md`, Rules, rule 5): there the cases are all, with no default.
pub(super) fn switch(
    mut writer: BlockWriter<'_, '_>,
    leaves: &[Id<Value>],
    kind: Kind,
    arm_of: &[Option<usize>],
    arms: usize,
) -> Result<Vec<Option<Reserved>>, NotLowered> {
    // Of a value of no tag, the walk of copies keeps the one arm a test
    // that ran or the type leaves (`theory.md`, Rules, 5), which goes on
    // in place (`cases`), and the checker refuses a `match` nothing tells.
    let (leaf, numbers) = numbers(kind, arm_of.len()).ok_or(NotLowered::Fault(
        "a value of no tag taken apart by several arms",
    ))?;
    let value = leaves
        .get(leaf)
        .copied()
        .ok_or(NotLowered::Fault("a variant with no leaf to read"))?;
    // A niche at an address is read as its number.
    let value = if writer.machine_type(value) == MachineType::Address {
        writer.number_of_address(value)
    } else {
        value
    };
    let machine_type = writer.machine_type(value);
    let mut taken = vec![false; arms];
    for &arm in arm_of.iter().flatten() {
        taken[arm] = true;
    }
    let reserved: Vec<Option<Reserved>> = taken
        .iter()
        .map(|&taken| taken.then(|| writer.reserve(&[])))
        .collect();
    let block_of = |arm: usize| reserved[arm].as_ref().map(Reserved::block);
    let default = match kind {
        Kind::Niche { held, .. } => arm_of[held].and_then(block_of),
        Kind::Tagged | Kind::Untagged => None,
    };
    let mut cases = Vec::new();
    for (constructor, arm) in arm_of.iter().enumerate() {
        let Some(block) = arm.and_then(block_of) else {
            continue;
        };
        if default == Some(block) || numbers[constructor] == u128::MAX {
            continue;
        }
        cases.push((number_bits(numbers[constructor], machine_type)?, block));
    }
    writer.switch(value, &cases, default);
    Ok(reserved)
}
