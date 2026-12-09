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
//! A callee is copied where it is in no cycle, is written, holds no slot
//! of the frame and no tail call, each of its returns gives a constant at
//! the leaf read, and the bodies copied for one call hold at most
//! `INSTRUCTIONS` instructions together. The bound changes speed, never
//! meaning: a call over it is a call and a switch.
//!
//! The plan reads the bodies and says how each return ends, in the order
//! the copy meets them; the copy follows it and searches nothing.
//!
//! Time: O(the instructions, blocks and operands of the bodies copied),
//! for the plan and for the copy. Space: a value and a block of the call
//! for each of the callee's.

use super::{BlockInWork, FunctionBuilder, Paused, word};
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
pub(crate) struct InPlace {
    bodies: Vec<Id<Function>>,
    endings: Vec<Ending>,
}

impl InPlace {
    /// The constants the returns give at the leaf read, each once.
    pub(crate) fn constants(&self) -> Vec<u64> {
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
    pub(crate) fn in_place(&self, function: Id<Function>, place: usize) -> Option<InPlace> {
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

    /// Ends the block set aside with a jump to a copy of the callee the
    /// plan is of, given `arguments`, and writes the copy, each return a
    /// jump to the block `arm` gives for its constant with the values it
    /// returns. Every block of the copy is written; none is left open.
    ///
    /// # Errors
    ///
    /// Where the plan is not of this program's bodies, or `arm` gives no
    /// block for a constant of the plan.
    pub(crate) fn put_in_place(
        &mut self,
        paused: Paused,
        plan: &InPlace,
        arguments: &[Id<Value>],
        arm: impl Fn(u64) -> Option<Id<Block>>,
    ) -> Result<(), &'static str> {
        let Self {
            program,
            blocks,
            instructions,
            values,
            operands,
            cases,
            masks,
            open,
            ..
        } = self;
        let program = &**program;
        let body_of = |function| {
            program
                .body(function)
                .ok_or("a body put in place is not written")
        };
        let mut copied: Vec<Vec<Id<Block>>> = Vec::with_capacity(plan.bodies.len());
        let first = body_of(plan.bodies[0])?;
        copied.push(reserve(first, paused.block, blocks, values));
        let entry = Target {
            block: copied[0][0],
            arguments: intern(operands, arguments),
        };
        let length = word(instructions.len()) - paused.start;
        blocks[paused.block.index()].written = Some((paused.start, length, End::Jump(entry)));
        *open = None;
        let mut endings = plan.endings.iter();
        for (number, &function) in plan.bodies.iter().enumerate() {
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

fn intern(operands: &mut Vec<Id<Value>>, values: &[Id<Value>]) -> Operands {
    let start = word(operands.len());
    operands.extend_from_slice(values);
    Operands {
        start,
        length: word(values.len()),
    }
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
