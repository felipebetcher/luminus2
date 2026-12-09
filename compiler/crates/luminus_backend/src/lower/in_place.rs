//! A `match` of a call's result where the call returns, continued in
//! place (`scratchpad/backend/code_form.md`, 3, item 1): the walk's half;
//! and the arms of a `match` as every walk of one reads them, and the
//! switch that goes to them.
//!
//! The code form copies the callee to the call and plans how each return
//! ends (`code/builder/in_place.rs`); here each arm a return reaches is
//! one block, the join point of its returns, whose parameters are the
//! leaves of the result, and its fields are bound from them as from any
//! scrutinee (`body.rs`). An arm no return reaches is not written. Where
//! the code form cannot copy the callee, the call is written and switched
//! on.
//!
//! Time: O(the arms, the constructors and the constants returned),
//! beside the copy. Space: a block for each arm reached.

use crate::code::declarations::Function;
use crate::code::function::{Block, Value};
use crate::code::{BlockWriter, FunctionBuilder, InPlace, MachineType, Paused, Reserved};
use crate::lower::built::number_bits;
use crate::lower::laid::{Kind, Laid, Laids, Shaped};
use crate::lower::not_lowered::{Form, NotLowered, waits};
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
    let (leaf, numbers) = numbers(kind, arm_of.len()).ok_or(waits(Form::UntaggedMatch))?;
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

/// A call matched in place, planned: the code form's plan, the arm of
/// each constant its returns give, and the leaves of its result.
pub(super) struct Planned {
    plan: InPlace,
    arm_of_constant: Vec<(u64, usize)>,
    leaves: Vec<MachineType>,
}

/// How a call of `function`, whose result of shape `laid` the arms take
/// apart, is continued in place; none where it cannot be.
pub(super) fn plan(
    builder: &FunctionBuilder<'_>,
    laids: &Laids,
    (function, laid): (Id<Function>, Id<Laid>),
    arms: &[WrittenArm],
) -> Result<Option<Planned>, NotLowered> {
    let shaped = laids.get(laid);
    let Shaped::Variant { kind, constructors } = &shaped.shape else {
        return Ok(None);
    };
    let Some((leaf, numbers)) = numbers(*kind, constructors.len()) else {
        return Ok(None);
    };
    let Some(&read) = shaped.leaves.get(leaf) else {
        return Ok(None);
    };
    let Some(plan) = builder.in_place(function, leaf) else {
        return Ok(None);
    };
    let arm_of = arm_of(arms, numbers.len());
    // The arm of each constant returned: of the constructor that holds
    // that number, else of the niche's held one.
    let mut arm_of_constant: Vec<(u64, usize)> = Vec::new();
    for bits in plan.constants() {
        let mut constructor = None;
        for (place, &number) in numbers.iter().enumerate() {
            if number != u128::MAX && number_bits(number, read)? == bits {
                constructor = Some(place);
            }
        }
        let constructor =
            constructor.or_else(|| numbers.iter().position(|&number| number == u128::MAX));
        let Some(arm) = constructor.and_then(|constructor| arm_of[constructor]) else {
            return Ok(None);
        };
        arm_of_constant.push((bits, arm));
    }
    Ok(Some(Planned {
        plan,
        arm_of_constant,
        leaves: shaped.leaves.clone(),
    }))
}

/// Ends the block set aside with the copy of the callee, given `given`,
/// each return a jump to the block of its arm; the block of each arm a
/// return reaches, by its place among the `arms`, in order.
pub(super) fn put(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    planned: &Planned,
    given: &[Id<Value>],
    arms: usize,
) -> Result<Vec<(usize, Reserved)>, NotLowered> {
    let writer = builder.resume(paused);
    let call = writer.block();
    let paused = writer.pause();
    let mut reserved: Vec<Option<Reserved>> = (0..arms).map(|_| None).collect();
    let mut block_of: Vec<Option<Id<Block>>> = vec![None; arms];
    for &(_, arm) in &planned.arm_of_constant {
        if block_of[arm].is_none() {
            let block = builder.reserve_under(call, &planned.leaves);
            block_of[arm] = Some(block.block());
            reserved[arm] = Some(block);
        }
    }
    let arm = |bits| {
        planned
            .arm_of_constant
            .iter()
            .find(|&&(constant, _)| constant == bits)
            .and_then(|&(_, arm)| block_of[arm])
    };
    builder
        .put_in_place(paused, &planned.plan, given, arm)
        .map_err(NotLowered::Fault)?;
    Ok(reserved
        .into_iter()
        .enumerate()
        .filter_map(|(place, block)| block.map(|block| (place, block)))
        .collect())
}
