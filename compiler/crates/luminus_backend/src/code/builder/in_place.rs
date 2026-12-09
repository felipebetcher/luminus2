//! A call whose result is matched where it returns, continued in place
//! (`scratchpad/backend/code_form.md`, 3, item 1): the finished callee's
//! blocks are copied to the call, and each return jumps to the arm of
//! the constructor it gives, so no tag is made and none is switched on.
//!
//! This is case-of-case with join points (Maurer et al., "Compiling
//! without continuations", PLDI 2017, section 3; GHC's `Note [Join points
//! and case-of-case]`, read in `GHC/Core.hs`): the match moves into the
//! callee's ends. GHC copies an alternative into each branch where it is
//! small and binds it as a join point where it is not; here an arm is
//! always a join point, one block the returns jump to, so an arm is
//! shared and never copied, and only the callee's body is. A return
//! that gives back exactly the results of a call just before it is that
//! call matched where it returns too, and its callee is copied in its
//! place the same way.
//!
//! The rule reads the form after erasure, once the body is whole
//! (`FunctionBuilder::finish`): a block whose last instruction is a call
//! and whose end switches on one of its results is that call matched, by
//! whatever path the result came: bound to a name, taken out of a record
//! or a tuple, or cast, it is the same value here. It holds where every
//! other read of the call's results is under a block of the switch in
//! the claimed tree, and each block of the switch is reached from the
//! switch alone. Each block of the switch then takes the results as its
//! parameters, and each read under it is renamed to them; a block no
//! return reaches is dropped, with every block only it reached.
//!
//! A callee is copied where it is in no cycle, is written, holds no slot
//! of the frame and no tail call, each of its returns gives a constant at
//! the leaf read, and the bodies copied for one call hold at most
//! `INSTRUCTIONS` instructions together. The bound changes speed, never
//! meaning: a call over it is a call and a switch.
//!
//! The plan reads the bodies and says how each return ends, in the order
//! the copy meets them; the copy follows it and searches nothing.
//!
//! Time: O(the blocks) to find the calls matched. Where one is, once for
//! all: O(the blocks, edges, instructions and operands of the body) to
//! check and rename the reads and to drop what no path reaches; and for
//! each call, O(the instructions, blocks and operands of the bodies
//! copied), for the plan and for the copy. Space: two numbers a value
//! and a few a block, and a value and a block of the call for each of
//! the callee's.

use super::{BlockInWork, FunctionBuilder, Unfinished, word};
use crate::code::declarations::{Convention, Function};
use crate::code::function::{
    Block, Body, Cases, End, Instruction, Mask, Operands, Operation, Renumber, Target, Value,
    Values,
};
use crate::code::types::MachineType;
use luminus_structures::{Id, Table};

/// The instructions the bodies copied for one call hold at most.
// tidy(constant): LLVM's threshold of inlining, 225, at its cost of 5 an instruction (`InlineCost.h`)
const INSTRUCTIONS: usize = 45;

/// How each return of the bodies copied for a call ends: the bodies in
/// the order they are copied, the callee first, and an ending for each
/// return in the order of its body and its block.
struct InPlace {
    bodies: Vec<Id<Function>>,
    endings: Vec<Ending>,
}

impl InPlace {
    /// The constants the returns give at the leaf read, each once.
    fn constants(&self) -> Vec<u64> {
        let mut constants: Vec<u64> = Vec::new();
        for ending in &self.endings {
            if let Ending::Arm(bits) = *ending
                && !constants.contains(&bits)
            {
                constants.push(bits);
            }
        }
        constants
    }
}

#[derive(Clone, Copy)]
enum Ending {
    /// To the arm of the constructor whose leaf is this constant.
    Arm(u64),
    /// To the next body copied, the callee of the call just before.
    Further,
}

/// A call matched where it returns: the block it ends, its results,
/// its plan, the block of the switch each constant returned goes to, and
/// the blocks of the switch, each once.
struct Site {
    block: Id<Block>,
    results: Values,
    plan: InPlace,
    arms: Vec<(u64, Id<Block>)>,
    targets: Vec<Id<Block>>,
}

/// Where a walk of the claimed tree is at a block.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Walked {
    Entered,
    Left,
}

/// Renumbers through a function, each value read the one `each` gives,
/// a list of operands in its place in the pool.
struct Through<'a, F> {
    operands: &'a mut Vec<Id<Value>>,
    each: &'a mut F,
}

impl<F: FnMut(Id<Value>) -> Id<Value>> Renumber for Through<'_, F> {
    fn value(&mut self, value: Id<Value>) -> Id<Value> {
        (self.each)(value)
    }

    fn operands(&mut self, operands: Operands) -> Operands {
        let start = operands.start as usize;
        for value in &mut self.operands[start..start + operands.length as usize] {
            *value = (self.each)(*value);
        }
        operands
    }

    fn mask(&mut self, mask: Mask) -> Mask {
        mask
    }
}

/// The callee of the call just before a return that gives back exactly
/// its results.
fn tail_callee(body: &Body, block: Id<Block>, returned: Operands) -> Option<Id<Function>> {
    let last = body.block(block).instructions().last()?;
    let instruction = body.instruction(last);
    let Operation::Call { function, .. } = instruction.operation else {
        return None;
    };
    let given = body.operands(returned).iter().copied();
    instruction.results.iter().eq(given).then_some(function)
}

impl FunctionBuilder<'_> {
    /// How a call of `function` whose result's leaf `place` is read is
    /// continued in place, where it can be.
    fn in_place(&self, function: Id<Function>, place: usize) -> Option<InPlace> {
        let program = &*self.program;
        let mut plan = InPlace {
            bodies: vec![function],
            endings: Vec::new(),
        };
        let mut instructions = 0;
        let mut next = 0;
        while let Some(&function) = plan.bodies.get(next) {
            next += 1;
            if program.function(function)?.convention() != Convention::Internal {
                return None;
            }
            let body = program.body(function)?;
            instructions += body.instructions.len();
            if instructions > INSTRUCTIONS {
                return None;
            }
            let mut constants: Vec<Option<u64>> = vec![None; body.value_count()];
            for block in body.blocks() {
                for instruction in body.block(block).instructions() {
                    let instruction = body.instruction(instruction);
                    if let Operation::Constant { bits, .. } = instruction.operation {
                        constants[instruction.results.first as usize] = Some(bits);
                    }
                    // A cell of the frame is made once on entry, and one
                    // of the stack is freed by the callee's return: put in
                    // place, neither would be.
                    if matches!(
                        instruction.operation,
                        Operation::Slot { .. } | Operation::StackCells { .. }
                    ) {
                        return None;
                    }
                }
                match body.end(block) {
                    End::Return(returned) => {
                        if let Some(callee) = tail_callee(body, block, returned) {
                            plan.bodies.push(callee);
                            plan.endings.push(Ending::Further);
                        } else {
                            let leaf = *body.operands(returned).get(place)?;
                            plan.endings.push(Ending::Arm(constants[leaf.index()]?));
                        }
                    }
                    End::TailCall { .. } => return None,
                    End::Jump(_) | End::Switch { .. } | End::Branch { .. } | End::Unreachable => {}
                }
            }
        }
        Some(plan)
    }

    /// The body, every block written, each call matched where it
    /// returns put in place.
    ///
    /// # Errors
    ///
    /// The first block reserved and never written.
    pub fn finish(mut self) -> Result<Body, Unfinished> {
        if let Some(index) = self.blocks.iter().position(|block| block.written.is_none()) {
            return Err(Unfinished::Unwritten(Id::from_index(index)));
        }
        self.match_in_place().map_err(Unfinished::NotAsPlanned)?;
        let mut blocks = Table::new();
        let mut ends = Vec::with_capacity(self.blocks.len());
        for (index, block) in self.blocks.into_iter().enumerate() {
            let Some((instructions_start, instructions_length, end)) = block.written else {
                return Err(Unfinished::Unwritten(Id::from_index(index)));
            };
            blocks.push(Block {
                parameters: block.parameters,
                instructions_start,
                instructions_length,
                dominator: block.dominator,
            });
            ends.push(end);
        }
        Ok(Body {
            blocks,
            ends,
            instructions: self.instructions,
            values: self.values,
            operands: self.operands,
            cases: self.cases,
            masks: self.masks,
        })
    }

    /// Each call matched where it returns put in place, and the blocks no
    /// path reaches after that dropped.
    ///
    /// # Errors
    ///
    /// Where a body copied is not as its plan read it.
    pub(super) fn match_in_place(&mut self) -> Result<(), &'static str> {
        let mut sites = self.sites();
        if sites.is_empty() {
            return Ok(());
        }
        let order = self.claimed_order();
        self.keep_read_under_arms(&mut sites, &order);
        if sites.is_empty() {
            return Ok(());
        }
        self.rename(&sites, &order);
        for site in &sites {
            self.put_in_place(site)?;
        }
        self.drop_unreached();
        Ok(())
    }

    /// Each block whose last instruction is a call and whose switch is on
    /// one of its results, where the call has a plan, each constant
    /// returned goes to a block of the switch, and those blocks take no
    /// parameter and are reached from the switch alone.
    fn sites(&self) -> Vec<Site> {
        let mut sites = Vec::new();
        for (index, held) in self.blocks.iter().enumerate() {
            let Some((
                start,
                length,
                End::Switch {
                    value,
                    cases,
                    default,
                },
            )) = held.written
            else {
                continue;
            };
            let Some(last) = (start + length).checked_sub(1).filter(|_| length > 0) else {
                continue;
            };
            let instruction = self.instructions[Id::from_index(last as usize)];
            let Operation::Call { function, .. } = instruction.operation else {
                continue;
            };
            let Some(place) = instruction
                .results
                .iter()
                .position(|result| result == value)
            else {
                continue;
            };
            let Some(plan) = self.in_place(function, place) else {
                continue;
            };
            let switched = self.switched(cases);
            let constants = plan.constants();
            let mut arms = Vec::new();
            for &bits in &constants {
                let block = switched
                    .iter()
                    .find(|&&(number, _)| number == bits)
                    .map(|&(_, block)| block)
                    .or(default);
                arms.extend(block.map(|block| (bits, block)));
            }
            if arms.len() != constants.len() {
                continue;
            }
            let mut targets: Vec<Id<Block>> = switched
                .iter()
                .map(|&(_, block)| block)
                .chain(default)
                .collect();
            targets.sort_unstable_by_key(|block| block.index());
            targets.dedup();
            if targets
                .iter()
                .any(|target| !self.blocks[target.index()].parameters.is_empty())
            {
                continue;
            }
            sites.push(Site {
                block: Id::from_index(index),
                results: instruction.results,
                plan,
                arms,
                targets,
            });
        }
        if sites.is_empty() {
            return sites;
        }
        // The edges into each block, less those of the switches kept: a
        // block of a switch is then reached from it alone where none is
        // left. A block two switches go to keeps the edges of the second.
        let mut entries = vec![0_u32; self.blocks.len()];
        for held in &self.blocks {
            if let Some((_, _, end)) = held.written {
                end.successors(&self.cases, |block| entries[block.index()] += 1);
            }
        }
        let mut taken = vec![false; self.blocks.len()];
        let mut kept = vec![false; sites.len()];
        for (place, site) in sites.iter().enumerate() {
            if site.targets.iter().any(|target| taken[target.index()]) {
                continue;
            }
            kept[place] = true;
            for target in &site.targets {
                taken[target.index()] = true;
            }
            if let Some((_, _, end)) = self.blocks[site.block.index()].written {
                end.successors(&self.cases, |block| entries[block.index()] -= 1);
            }
        }
        let mut place = 0;
        sites.retain(|site| {
            place += 1;
            kept[place - 1]
                && site
                    .targets
                    .iter()
                    .all(|target| entries[target.index()] == 0)
        });
        sites
    }

    fn switched(&self, cases: Cases) -> &[(u64, Id<Block>)] {
        let start = cases.start as usize;
        &self.cases[start..start + cases.length as usize]
    }

    /// The blocks in the order of a walk of the claimed tree from the
    /// entry, each when the walk enters it and when it leaves it.
    fn claimed_order(&self) -> Vec<(Id<Block>, Walked)> {
        let count = self.blocks.len();
        let mut first_child: Vec<Option<Id<Block>>> = vec![None; count];
        let mut next_sibling: Vec<Option<Id<Block>>> = vec![None; count];
        for (index, held) in self.blocks.iter().enumerate().rev() {
            if let Some(parent) = held.dominator {
                next_sibling[index] = first_child[parent.index()];
                first_child[parent.index()] = Some(Id::from_index(index));
            }
        }
        let mut order = Vec::with_capacity(2 * count);
        let mut stack = vec![(Id::from_index(0), Walked::Entered)];
        while let Some((block, walked)) = stack.pop() {
            order.push((block, walked));
            if walked == Walked::Left {
                continue;
            }
            stack.push((block, Walked::Left));
            let mut child = first_child[block.index()];
            while let Some(next) = child {
                stack.push((next, Walked::Entered));
                child = next_sibling[next.index()];
            }
        }
        order
    }

    /// Keeps the calls whose results are read, past their switch, only
    /// under a block of it.
    fn keep_read_under_arms(&mut self, sites: &mut Vec<Site>, order: &[(Id<Block>, Walked)]) {
        let mut owner: Vec<Option<usize>> = vec![None; self.values.len()];
        let mut arm_of: Vec<Option<usize>> = vec![None; self.blocks.len()];
        for (place, site) in sites.iter().enumerate() {
            for result in site.results.iter() {
                owner[result.index()] = Some(place);
            }
            for target in &site.targets {
                arm_of[target.index()] = Some(place);
            }
        }
        let switches: Vec<Id<Block>> = sites.iter().map(|site| site.block).collect();
        let mut inside = vec![false; sites.len()];
        let mut read_outside = vec![false; sites.len()];
        for &(block, walked) in order {
            let arm = arm_of[block.index()];
            if walked == Walked::Left {
                if let Some(site) = arm {
                    inside[site] = false;
                }
                continue;
            }
            if let Some(site) = arm {
                inside[site] = true;
            }
            self.renumber_block(block, &mut |value| {
                if let Some(site) = owner[value.index()]
                    && !inside[site]
                    && switches[site] != block
                {
                    read_outside[site] = true;
                }
                value
            });
        }
        let mut place = 0;
        sites.retain(|_| {
            place += 1;
            !read_outside[place - 1]
        });
    }

    /// Gives each block of the switches of `sites` the results of its
    /// call as parameters, and renames each read under it to them.
    fn rename(&mut self, sites: &[Site], order: &[(Id<Block>, Walked)]) {
        let mut arm_of: Vec<Option<usize>> = vec![None; self.blocks.len()];
        for (place, site) in sites.iter().enumerate() {
            let types: Vec<MachineType> = site
                .results
                .iter()
                .map(|result| self.values[result].machine_type)
                .collect();
            for target in &site.targets {
                self.blocks[target.index()].parameters = self.new_values(&types);
                arm_of[target.index()] = Some(place);
            }
        }
        let mut renamed: Vec<Option<Id<Value>>> = vec![None; self.values.len()];
        for &(block, walked) in order {
            let Some(site) = arm_of[block.index()] else {
                if walked == Walked::Entered {
                    self.renumber_block(block, &mut |value| {
                        renamed[value.index()].unwrap_or(value)
                    });
                }
                continue;
            };
            let parameters = self.blocks[block.index()].parameters;
            for (result, parameter) in sites[site].results.iter().zip(parameters.iter()) {
                renamed[result.index()] = (walked == Walked::Entered).then_some(parameter);
            }
            if walked == Walked::Entered {
                self.renumber_block(block, &mut |value| renamed[value.index()].unwrap_or(value));
            }
        }
    }

    /// Writes each instruction and the end of `block` again, each value
    /// it reads the one `each` gives for it.
    fn renumber_block(&mut self, block: Id<Block>, each: &mut impl FnMut(Id<Value>) -> Id<Value>) {
        let Some((start, length, end)) = self.blocks[block.index()].written else {
            return;
        };
        let mut through = Through {
            operands: &mut self.operands,
            each,
        };
        for index in start..start + length {
            let instruction = &mut self.instructions[Id::from_index(index as usize)];
            instruction.operation = instruction.operation.renumbered(&mut through);
        }
        let end = end.renumbered(&mut through);
        self.blocks[block.index()].written = Some((start, length, end));
    }

    /// Ends the block of the call matched with a jump to a copy of the
    /// callee the plan is of, given the call's arguments, and writes the
    /// copy, each return a jump to the block of its constant with the
    /// values it returns. The call is left out of its block.
    fn put_in_place(&mut self, site: &Site) -> Result<(), &'static str> {
        let Self {
            program,
            blocks,
            instructions,
            values,
            operands,
            cases,
            masks,
            ..
        } = self;
        let program = &**program;
        let body_of = |function| {
            program
                .body(function)
                .ok_or("a body put in place is not written")
        };
        let Some((start, length, _)) = blocks[site.block.index()].written else {
            return Err("a call matched in a block not written");
        };
        let length = length
            .checked_sub(1)
            .ok_or("a call matched in a block of no instruction")?;
        let Operation::Call { arguments, .. } =
            instructions[Id::from_index((start + length) as usize)].operation
        else {
            return Err("a call matched that is not a call");
        };
        let mut copied: Vec<Vec<Id<Block>>> = Vec::with_capacity(site.plan.bodies.len());
        let first = body_of(site.plan.bodies[0])?;
        copied.push(reserve(first, site.block, blocks, values));
        let entry = Target {
            block: copied[0][0],
            arguments,
        };
        blocks[site.block.index()].written = Some((start, length, End::Jump(entry)));
        let arm = |bits| {
            site.arms
                .iter()
                .find(|&&(constant, _)| constant == bits)
                .map(|&(_, block)| block)
        };
        let mut endings = site.plan.endings.iter();
        for (number, &function) in site.plan.bodies.iter().enumerate() {
            let body = body_of(function)?;
            let mut into = Renumbering {
                body,
                values: vec![None; body.value_count()],
                operands,
                masks,
                missing: false,
            };
            for (block, &copy) in body.blocks().zip(&copied[number]) {
                let parameters = blocks[copy.index()].parameters;
                for (value, own) in body.block(block).parameters.iter().zip(parameters.iter()) {
                    into.values[value.index()] = Some(own);
                }
            }
            for block in body.blocks() {
                let copy = copied[number][block.index()];
                let ending = match body.end(block) {
                    End::Return(_) => Some(
                        *endings
                            .next()
                            .ok_or("a return the plan has no ending for")?,
                    ),
                    End::Jump(_)
                    | End::Switch { .. }
                    | End::Branch { .. }
                    | End::TailCall { .. }
                    | End::Unreachable => None,
                };
                let held = body.block(block);
                let further = matches!(ending, Some(Ending::Further));
                let kept = held.instructions_length as usize - usize::from(further);
                let start = word(instructions.len());
                for instruction in held.instructions().take(kept) {
                    let instruction = body.instruction(instruction);
                    let operation = instruction.operation.renumbered(&mut into);
                    let results = new_values(
                        values,
                        instruction
                            .results
                            .iter()
                            .map(|value| body.machine_type(value)),
                    );
                    for (value, own) in instruction.results.iter().zip(results.iter()) {
                        into.values[value.index()] = Some(own);
                    }
                    instructions.push(Instruction { operation, results });
                }
                let end = match (body.end(block), ending) {
                    (End::Jump(target), _) => End::Jump(into.target(target, &copied[number])),
                    (
                        End::Branch {
                            condition,
                            then,
                            otherwise,
                        },
                        _,
                    ) => End::Branch {
                        condition: into.value(condition),
                        then: into.target(then, &copied[number]),
                        otherwise: into.target(otherwise, &copied[number]),
                    },
                    (
                        End::Switch {
                            value,
                            cases: switched,
                            default,
                        },
                        _,
                    ) => {
                        let start = word(cases.len());
                        cases.extend(
                            body.cases(switched)
                                .iter()
                                .map(|&(number_of, to)| (number_of, copied[number][to.index()])),
                        );
                        End::Switch {
                            value: into.value(value),
                            cases: Cases {
                                start,
                                length: switched.length,
                            },
                            default: default.map(|default| copied[number][default.index()]),
                        }
                    }
                    (End::Return(returned), Some(Ending::Arm(bits))) => End::Jump(Target {
                        block: arm(bits).ok_or("a constant returned with no arm")?,
                        arguments: into.operands(returned),
                    }),
                    (End::Return(_), Some(Ending::Further)) => {
                        let last = body
                            .block(block)
                            .instructions()
                            .last()
                            .ok_or("a return in place with no call before it")?;
                        let Operation::Call {
                            function,
                            arguments,
                        } = body.instruction(last).operation
                        else {
                            return Err("a return in place with no call before it");
                        };
                        let callee = body_of(function)?;
                        copied.push(reserve(callee, copy, blocks, values));
                        let entry = copied[copied.len() - 1][0];
                        End::Jump(Target {
                            block: entry,
                            arguments: into.operands(arguments),
                        })
                    }
                    (End::Unreachable, _) => End::Unreachable,
                    (End::Return(_), None) | (End::TailCall { .. }, _) => {
                        return Err("an end the plan does not put in place");
                    }
                };
                let length = word(instructions.len()) - start;
                blocks[copy.index()].written = Some((start, length, end));
            }
            if into.missing {
                return Err("a value read before the copy defines it");
            }
        }
        Ok(())
    }
}

impl FunctionBuilder<'_> {
    /// Drops the blocks no path from the entry reaches, the others in
    /// their order, so a dominator keeps the smaller index.
    fn drop_unreached(&mut self) {
        let mut reached = vec![false; self.blocks.len()];
        let mut stack = vec![Id::<Block>::from_index(0)];
        reached[0] = true;
        while let Some(block) = stack.pop() {
            if let Some((_, _, end)) = self.blocks[block.index()].written {
                end.successors(&self.cases, |next| {
                    if !reached[next.index()] {
                        reached[next.index()] = true;
                        stack.push(next);
                    }
                });
            }
        }
        if reached.iter().all(|&reached| reached) {
            return;
        }
        let mut kept = 0;
        let new: Vec<usize> = reached
            .iter()
            .map(|&reached| {
                kept += usize::from(reached);
                kept.saturating_sub(1)
            })
            .collect();
        let renumber = |block: Id<Block>| Id::from_index(new[block.index()]);
        let blocks = std::mem::take(&mut self.blocks);
        for (held, _) in blocks
            .into_iter()
            .zip(&reached)
            .filter(|(_, reached)| **reached)
        {
            let written = held.written.map(|(start, length, end)| {
                let end = match end {
                    End::Jump(target) => End::Jump(Target {
                        block: renumber(target.block),
                        ..target
                    }),
                    End::Branch {
                        condition,
                        then,
                        otherwise,
                    } => End::Branch {
                        condition,
                        then: Target {
                            block: renumber(then.block),
                            ..then
                        },
                        otherwise: Target {
                            block: renumber(otherwise.block),
                            ..otherwise
                        },
                    },
                    End::Switch {
                        value,
                        cases,
                        default,
                    } => {
                        let start = cases.start as usize;
                        for case in &mut self.cases[start..start + cases.length as usize] {
                            case.1 = renumber(case.1);
                        }
                        End::Switch {
                            value,
                            cases,
                            default: default.map(renumber),
                        }
                    }
                    End::Return(_) | End::TailCall { .. } | End::Unreachable => end,
                };
                (start, length, end)
            });
            self.blocks.push(BlockInWork {
                parameters: held.parameters,
                dominator: held.dominator.map(renumber),
                written,
            });
        }
    }
}

/// A block of the call for each of `body`'s, with parameters of their
/// types, the entry's under `under` and each other under the copy of
/// its own dominator.
fn reserve(
    body: &Body,
    under: Id<Block>,
    blocks: &mut Vec<BlockInWork>,
    values: &mut Table<Value>,
) -> Vec<Id<Block>> {
    let mut copies: Vec<Id<Block>> = Vec::with_capacity(body.block_count());
    for block in body.blocks() {
        let held = body.block(block);
        let parameters = new_values(
            values,
            held.parameters.iter().map(|value| body.machine_type(value)),
        );
        let dominator = held
            .dominator
            .and_then(|dominator| copies.get(dominator.index()).copied())
            .unwrap_or(under);
        copies.push(Id::from_index(blocks.len()));
        blocks.push(BlockInWork {
            parameters,
            dominator: Some(dominator),
            written: None,
        });
    }
    copies
}

fn new_values(values: &mut Table<Value>, types: impl Iterator<Item = MachineType>) -> Values {
    let first = word(values.len());
    let mut count = 0;
    for machine_type in types {
        values.push(Value { machine_type });
        count += 1;
    }
    Values { first, count }
}

/// The call's own value for each of a body copied, and its pools.
struct Renumbering<'a> {
    body: &'a Body,
    values: Vec<Option<Id<Value>>>,
    operands: &'a mut Vec<Id<Value>>,
    masks: &'a mut Vec<u32>,
    /// Whether a value was read the copy has not defined, which a
    /// verified body cannot hold.
    missing: bool,
}

impl Renumbering<'_> {
    fn target(&mut self, target: Target, copied: &[Id<Block>]) -> Target {
        Target {
            block: copied[target.block.index()],
            arguments: self.operands(target.arguments),
        }
    }
}

impl Renumber for Renumbering<'_> {
    fn value(&mut self, value: Id<Value>) -> Id<Value> {
        if let Some(own) = self.values[value.index()] {
            own
        } else {
            self.missing = true;
            value
        }
    }

    fn operands(&mut self, operands: Operands) -> Operands {
        let start = word(self.operands.len());
        for place in 0..operands.length as usize {
            let value = self.body.operands(operands)[place];
            let own = self.value(value);
            self.operands.push(own);
        }
        Operands {
            start,
            length: operands.length,
        }
    }

    fn mask(&mut self, mask: Mask) -> Mask {
        let start = word(self.masks.len());
        self.masks.extend_from_slice(self.body.mask(mask));
        Mask {
            start,
            length: mask.length,
        }
    }
}
