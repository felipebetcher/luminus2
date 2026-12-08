//! The body of one function of the code form, from the body of a copy
//! (`scratchpad/backend/code_form.md`, 1, Blocks and joins).
//!
//! A node lowers to its leaves (`laid.rs`), the shape it is expected to
//! have handed down from where its value goes: the slot it is bound to,
//! the parameter it fills, the result of the copy. A node whose place
//! says nothing gives its own: a slot's, a call's result.
//!
//! **Where a value goes** is its exit: onto the stack of values, the
//! block going on; back from the function; or to a join point with its
//! leaves. A `match`, a sequence that takes a case apart and a label's
//! entry end their block, and
//! each arm gives its value to the exit; where the value goes onto the
//! stack, the arms meet in a join point of the construct, whose
//! parameters are the value. A join point is reserved where the first
//! jump to it is written, under the block its construct began in, so a
//! point no path reaches is never made.
//!
//! **A loop** is the join point of its body (`language/compilation.md`,
//! Control): its first jump is the entry, which reserves the head of the
//! loop with a parameter for each leaf of its written variables, and its
//! body runs from there with the exit of the entry. Every later jump to
//! it is a turn, the jump back to the head. **A label** is the rest of
//! the sequence after it, entered by the jumps that end its entry; a
//! path of the entry that ends in no such jump gives the sequence's
//! value, as one that leaves the loop does.
//!
//! **A match** reads the tag, or the leaf of the niche, and jumps: a
//! switch, the cases of the constructors of one arm going to its block,
//! and the default to the last arm. Fields are bound from the leaves of
//! the scrutinee, which every arm reads in scope; a projection is no
//! instruction. **An access of memory**
//! is a row of `memory.lus` at the layout of its `Type` argument
//! (`memory.rs`).
//!
//! The walk keeps a stack of the work waiting and of the values made, so
//! the depth of a body is not the depth of the thread's stack. Where a
//! path has ended, the work of that path is dropped until the next block
//! of the construct opens, which takes the stack of values back to its
//! height at the construct's start.
//!
//! Time: O(the nodes of the body and the leaves they move), with a lookup
//! for each join point jumped to. Space: the leaves of each slot and of
//! the values waiting, and the work waiting.

use crate::code::Paused;
use crate::code::declarations::{Data, Function, Symbol};
use crate::code::function::{Block, Value};
use crate::code::{BlockWriter, FunctionBuilder, MachineType, NoWrap, Width};
use crate::lower::built::{Built, Given, bits, given_leaves, number_bits, number_of};
use crate::lower::laid::{Kind, Laid, Laids, Shaped};
use crate::lower::memory::{self, Access};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use crate::lower::rows::{self, placed};
use crate::lower::runs::{Runs, text_bytes};
use crate::lower::work::{Exit, Expect, Made, Point, Scrutinee, Target, Work, leaves};
use luminus_copies::{Callee, Copies, Copy, List, Node, Row, Slot};
use luminus_structures::{Id, Map};

/// What the program around a body gives it.
pub(super) struct Around<'a> {
    pub(super) copies: &'a Copies,
    pub(super) runs: &'a [Runs],
    /// The function of each copy but `main`'s.
    pub(super) functions: &'a Map<Id<Copy>, Id<Function>>,
    /// The object of each static cell the copies reach.
    pub(super) cells: &'a Map<Id<luminus_copies::Data>, Id<Data>>,
}

/// What a walk leaves: the builder, the block open at the end of the
/// body where a path goes on to it, and the body's value there.
pub(super) struct Ran<'program> {
    pub(super) builder: FunctionBuilder<'program>,
    pub(super) open: Option<Paused>,
    pub(super) last: Option<Vec<Id<Value>>>,
}

/// The walk of one body.
pub(super) struct Walk<'a, 'program> {
    around: &'a Around<'a>,
    laids: &'a mut Laids,
    copy: &'a Copy,
    copy_id: Id<Copy>,
    builder: FunctionBuilder<'program>,
    current: Option<Paused>,
    held: Vec<Option<Made>>,
    made: Vec<Made>,
    work: Vec<Work>,
    points: Vec<Point>,
    targets: Map<Id<Node>, Target>,
}

impl<'a, 'program> Walk<'a, 'program> {
    /// The walk of the body of a copy into its function, whose entry's
    /// parameters are the leaves of its binders in the program.
    pub(super) fn new(
        around: &'a Around<'a>,
        laids: &'a mut Laids,
        copy_id: Id<Copy>,
        builder: FunctionBuilder<'program>,
        entry: crate::code::Reserved,
    ) -> Result<Self, NotLowered> {
        let copy = around.copies.copy(copy_id);
        let slots =
            usize::try_from(copy.slots()).map_err(|_| NotLowered::Fault("a frame too large"))?;
        let mut walk = Self {
            around,
            laids,
            copy,
            copy_id,
            builder,
            current: None,
            held: (0..slots).map(|_| None).collect(),
            made: Vec::new(),
            work: Vec::new(),
            points: Vec::new(),
            targets: Map::default(),
        };
        let writer = walk.builder.open(entry);
        let parameters = writer.parameters();
        walk.current = Some(writer.pause());
        let mut at = 0;
        for slot in 0..copy.parameters() {
            let laid = walk.slot_laid(Slot(slot))?;
            let count = laid.map_or(0, |laid| walk.laids.get(laid).leaves.len());
            let leaves = (at..at + count)
                .map(|place| {
                    parameters
                        .get(place)
                        .ok_or(NotLowered::Fault("a binder past the entry"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            at += count;
            walk.held[slot as usize] = Some(Made { leaves, laid });
        }
        Ok(walk)
    }

    /// The shape of a slot of the frame.
    fn slot_laid(&mut self, slot: Slot) -> Result<Option<Id<Laid>>, NotLowered> {
        let frame = self.around.copies.frame(self.copy_id);
        match frame.get(slot.0 as usize).copied().flatten() {
            Some(layout) => Ok(Some(
                self.laids.of_layout(self.around.copies.layouts(), layout)?,
            )),
            None => Ok(None),
        }
    }

    fn expect_of_slot(&mut self, slot: Slot) -> Result<Expect, NotLowered> {
        Ok(self.slot_laid(slot)?.map_or(Expect::Own, Expect::Laid))
    }

    /// Lowers the body, its value given to `exit` as `expect` says; the
    /// function's body, and the block open at its end, if any path goes
    /// on to it.
    pub(super) fn run(
        mut self,
        expect: Option<Id<Laid>>,
        exit_by_return: bool,
    ) -> Result<Ran<'program>, NotLowered> {
        let body = self
            .copy
            .body()
            .ok_or(NotLowered::Fault("a copy with no body"))?;
        let expect = expect.map_or(Expect::Nothing, Expect::Laid);
        let exit = if exit_by_return {
            Exit::Return
        } else {
            Exit::Push
        };
        self.work.push(Work::Lower(body, expect, exit));
        while let Some(next) = self.work.pop() {
            let opens = matches!(next, Work::Open { .. } | Work::Arm { block: Some(_), .. });
            if self.current.is_none() && !opens {
                continue;
            }
            self.step(next)?;
        }
        let last = if exit_by_return || self.current.is_none() {
            None
        } else {
            Some(self.made.pop().map(|made| made.leaves).unwrap_or_default())
        };
        Ok(Ran {
            builder: self.builder,
            open: self.current,
            last,
        })
    }

    fn writer(&mut self) -> Result<BlockWriter<'_, 'program>, NotLowered> {
        Ok(self.writer_and_shapes()?.0)
    }

    /// A writer where the path goes, and the shapes laid, which a value
    /// is written at.
    fn writer_and_shapes(&mut self) -> Result<(BlockWriter<'_, 'program>, &Laids), NotLowered> {
        let paused = self
            .current
            .take()
            .ok_or(NotLowered::Fault("a value made where no path goes"))?;
        Ok((self.builder.resume(paused), self.laids))
    }

    fn push(&mut self, leaves: Vec<Id<Value>>, laid: Option<Id<Laid>>) {
        self.made.push(Made { leaves, laid });
    }

    fn take(&mut self, count: usize) -> Result<Vec<Made>, NotLowered> {
        let start = self
            .made
            .len()
            .checked_sub(count)
            .ok_or(NotLowered::Fault("fewer values than the work takes"))?;
        Ok(self.made.split_off(start))
    }

    fn take_one(&mut self) -> Result<Made, NotLowered> {
        self.made
            .pop()
            .ok_or(NotLowered::Fault("no value where the work takes one"))
    }

    fn step(&mut self, next: Work) -> Result<(), NotLowered> {
        match next {
            Work::Lower(node, expect, exit) => self.lower(node, expect, exit),
            Work::Statement(node, expect, exit) => self.statement(node, expect, exit),
            Work::Exit(exit) => {
                let made = self.take_one()?;
                self.exit(made, exit)
            }
            Work::Bind(slot) => {
                let made = self.take_one()?;
                if let Some(slot) = slot {
                    let place = self
                        .held
                        .get_mut(slot.0 as usize)
                        .ok_or(NotLowered::Fault("a slot outside its frame"))?;
                    *place = Some(made);
                }
                Ok(())
            }
            Work::Call {
                symbol,
                arguments,
                kept,
                laid,
            } => {
                let given = leaves(self.take(arguments)?);
                let mut writer = self.writer()?;
                let results = writer.call_symbol(symbol, &given);
                self.current = Some(writer.pause());
                let results = if kept {
                    results.iter().collect()
                } else {
                    Vec::new()
                };
                self.push(results, laid.filter(|_| kept));
                Ok(())
            }
            Work::Instruction {
                declared,
                arguments,
                keys,
                laid,
            } => {
                let Some(Runs::Instruction { row, prototype, .. }) = self.around.runs.get(declared)
                else {
                    return Err(NotLowered::Fault("an instruction of no row"));
                };
                let given = leaves(self.take(arguments)?);
                let (mut writer, laids) = self.writer_and_shapes()?;
                let results = rows::instruction(&mut writer, *row, prototype, &given, &keys)
                    .and_then(|given| given_leaves(&mut writer, laids, laid, given));
                self.current = Some(writer.pause());
                self.push(results.map_err(NotLowered::Fault)?, laid);
                Ok(())
            }
            Work::Memory {
                access,
                layout,
                element,
                arguments,
                laid,
                symbol,
            } => self.memory((access, symbol), layout, element, arguments, laid),
            Work::End { symbol } => {
                let status = leaves(vec![self.take_one()?]);
                let [status] = status[..] else {
                    return Err(NotLowered::Fault("a status of other than one word"));
                };
                // C converts the status to its `int`: its low 32 bits.
                let mut writer = self.writer()?;
                let status = writer.convert(status, Width::Bits32, false, NoWrap::default());
                writer.call_symbol(symbol, &[status]);
                writer.unreachable();
                Ok(())
            }
            Work::CallCopy {
                function,
                arguments,
                laid,
            } => {
                let given = leaves(self.take(arguments)?);
                let mut writer = self.writer()?;
                let results = writer.call(function, &given);
                self.current = Some(writer.pause());
                self.push(results.iter().collect(), laid);
                Ok(())
            }
            Work::Gather { count, laid } => {
                let gathered = leaves(self.take(count)?);
                self.push(gathered, laid);
                Ok(())
            }
            Work::Repeat { count, laid } => {
                let item = self.take_one()?.leaves;
                let count = usize::try_from(count).map_err(|_| waits(Form::Memory))?;
                let laid = match laid {
                    Expect::Laid(laid) => Some(laid),
                    Expect::Own | Expect::Nothing => None,
                };
                self.push(item.repeat(count), laid);
                Ok(())
            }
            Work::Construct { laid, constructor } => self.construct(laid, constructor),
            Work::Select { field } => self.select(field),
            Work::Branch { arms, expect, exit } => self.branch(arms, expect, exit),
            Work::Take {
                constructor,
                fields,
                others,
                expect,
                exit,
            } => self.take_apart(constructor, fields, others, expect, exit),
            Work::Arm {
                block,
                scrutinee,
                constructor,
                fields,
                body,
                height,
            } => self.arm(block, &scrutinee, constructor, fields, body, height),
            Work::Jump {
                target,
                count,
                expect,
                exit,
            } => self.jump(target, count, expect, exit),
            Work::Open {
                point,
                slots,
                laid,
                height,
            } => self.open(point, slots, laid, height),
        }
    }

    /// An access of memory: the leaves it gives, laid at its result.
    fn memory(
        &mut self,
        (access, symbol): (Access, Option<Id<Symbol>>),
        layout: Id<luminus_copies::Layout>,
        element: Id<Laid>,
        arguments: usize,
        laid: Option<Id<Laid>>,
    ) -> Result<(), NotLowered> {
        let given = leaves(self.take(arguments)?);
        let measure = self.around.copies.layouts().size_and_align(layout);
        let paused = self
            .current
            .take()
            .ok_or(NotLowered::Fault("an access of memory where no path goes"))?;
        let (paused, results) = memory::access(
            &mut self.builder,
            paused,
            self.laids,
            (access, element, measure),
            &given,
            symbol,
        )?;
        let mut writer = self.builder.resume(paused);
        let results = if access.writes() {
            Ok(Vec::new())
        } else {
            given_leaves(&mut writer, self.laids, laid, Given::Leaves(results))
        };
        self.current = Some(writer.pause());
        self.push(
            results.map_err(NotLowered::Fault)?,
            laid.filter(|_| !access.writes()),
        );
        Ok(())
    }

    /// Gives a value to its exit.
    fn exit(&mut self, made: Made, exit: Exit) -> Result<(), NotLowered> {
        match exit {
            Exit::Push => {
                self.made.push(made);
                Ok(())
            }
            Exit::Return => {
                let writer = self.writer()?;
                writer.give(&made.leaves);
                Ok(())
            }
            Exit::Point(point) => self.jump_to_point(point, &made.leaves),
        }
    }

    /// A jump to a join point, which reserves it the first time.
    fn jump_to_point(&mut self, point: usize, given: &[Id<Value>]) -> Result<(), NotLowered> {
        let found = self
            .points
            .get_mut(point)
            .ok_or(NotLowered::Fault("a join point not made"))?;
        let block = match found.block {
            Some(block) => block,
            None => {
                let reserved = self
                    .builder
                    .reserve_under(found.dominator, &found.parameters);
                let block = reserved.block();
                found.reserved = Some(reserved);
                found.block = Some(block);
                block
            }
        };
        let arguments = if found.parameters.is_empty() {
            &[][..]
        } else {
            given
        };
        let writer = self.writer()?;
        writer.jump(block, arguments);
        Ok(())
    }

    /// A new join point under the open block.
    fn point(&mut self, parameters: Vec<MachineType>) -> Result<usize, NotLowered> {
        let paused = self
            .current
            .take()
            .ok_or(NotLowered::Fault("a join point where no path goes"))?;
        let writer = self.builder.resume(paused);
        let dominator = writer.block();
        self.current = Some(writer.pause());
        self.points.push(Point {
            dominator,
            parameters,
            reserved: None,
            block: None,
        });
        Ok(self.points.len() - 1)
    }

    fn leaves_of(&self, expect: Expect) -> Vec<MachineType> {
        match expect {
            Expect::Laid(laid) => self.laids.get(laid).leaves.clone(),
            Expect::Own | Expect::Nothing => Vec::new(),
        }
    }

    fn lower(&mut self, node: Id<Node>, expect: Expect, exit: Exit) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let read = copies.read(node);
        match read {
            Node::Sequence { statements, result } => {
                let statements = copies.items(statements);
                // A case taken apart and a label's entry give the
                // sequence's value from inside the sequence.
                let takes = statements.iter().any(|&statement| {
                    matches!(
                        copies.read(statement),
                        Node::Take { .. } | Node::Label { .. }
                    )
                });
                let exit = if exit == Exit::Push && takes {
                    self.merge(expect)?
                } else {
                    exit
                };
                self.work.push(Work::Lower(result, expect, exit));
                for &statement in statements.iter().rev() {
                    self.work.push(Work::Statement(statement, expect, exit));
                }
                return Ok(());
            }
            Node::Match { scrutinee, arms } => {
                self.work.push(Work::Branch { arms, expect, exit });
                self.work
                    .push(Work::Lower(scrutinee, Expect::Own, Exit::Push));
                return Ok(());
            }
            Node::Jump { target, arguments } => {
                return self.jump_arguments(target, arguments, expect, exit);
            }
            Node::Unwritten
            | Node::Erased
            | Node::Local(_)
            | Node::Number { .. }
            | Node::Items(_)
            | Node::Repeated { .. }
            | Node::Data(_)
            | Node::Tuple(_)
            | Node::Constructed { .. }
            | Node::Code(_)
            | Node::Field { .. }
            | Node::FieldAddress { .. }
            | Node::Call { .. }
            | Node::CallValue { .. }
            | Node::Function { .. }
            | Node::Bind { .. }
            | Node::Arm { .. }
            | Node::Take { .. }
            | Node::Join { .. }
            | Node::Label { .. } => {}
        }
        if exit != Exit::Push {
            self.work.push(Work::Exit(exit));
        }
        match read {
            Node::Erased => self.push(Vec::new(), None),
            Node::Local(slot) => {
                let held = self
                    .held
                    .get(slot.0 as usize)
                    .and_then(Option::as_ref)
                    .ok_or(NotLowered::Fault("a slot read before it is bound"))?;
                let (leaves, laid) = (held.leaves.clone(), held.laid);
                if matches!(expect, Expect::Nothing) {
                    self.push(Vec::new(), None);
                } else {
                    self.push(leaves, laid);
                }
            }
            Node::Number {
                negative,
                magnitude,
            } => match expect {
                Expect::Nothing => self.push(Vec::new(), None),
                Expect::Own => return Err(waits(Form::NumberOfNoWidth)),
                Expect::Laid(laid) => {
                    let [machine_type] = self.laids.get(laid).leaves[..] else {
                        return Err(NotLowered::Fault("a number of no scalar"));
                    };
                    let bits = bits(copies.words(magnitude), negative, machine_type)?;
                    let mut writer = self.writer()?;
                    let constant = writer.constant(machine_type, bits);
                    self.current = Some(writer.pause());
                    self.push(vec![constant], Some(laid));
                }
            },
            Node::Tuple(fields) => self.record(copies.items(fields), 0, expect)?,
            Node::Constructed {
                constructor,
                fields,
            } => self.record(copies.items(fields), constructor, expect)?,
            Node::Field { value, field } => {
                self.work.push(Work::Select { field });
                self.work.push(Work::Lower(value, Expect::Own, Exit::Push));
            }
            Node::Call {
                callee: Callee::Declared(declared),
                arguments,
            } => {
                let arguments = copies.items(arguments);
                if let Some(bytes) = self.call(declared, arguments, expect)? {
                    let mut writer = self.writer()?;
                    let address = writer.address_of_bytes(&bytes);
                    self.current = Some(writer.pause());
                    self.push(vec![address], None);
                }
            }
            Node::Call {
                callee: Callee::Copy(callee),
                arguments,
            } => self.call_copy(callee, copies.items(arguments))?,
            Node::Items(items) => self.items(copies.items(items), expect)?,
            Node::Repeated { item, count } => {
                let count = number_of(copies.words(count))?;
                let (element, cells) = self.array_expected(expect)?;
                if cells != count {
                    return Err(NotLowered::Fault(
                        "an array of another length than its type",
                    ));
                }
                self.work.push(Work::Repeat {
                    count,
                    laid: expect,
                });
                self.work
                    .push(Work::Lower(item, Expect::Laid(element), Exit::Push));
            }
            Node::FieldAddress { .. } => return Err(waits(Form::FieldAddress)),
            Node::Data(data) => {
                let cell = *self
                    .around
                    .cells
                    .get(&data)
                    .ok_or(NotLowered::Fault("a static cell not laid"))?;
                let mut writer = self.writer()?;
                let address = writer.data_address(cell);
                self.current = Some(writer.pause());
                self.push(vec![address], None);
            }
            Node::Code(_) | Node::CallValue { .. } | Node::Function { .. } => {
                return Err(waits(Form::FunctionValue));
            }
            Node::Unwritten => return Err(waits(Form::Unwritten)),
            Node::Bind { .. }
            | Node::Arm { .. }
            | Node::Take { .. }
            | Node::Join { .. }
            | Node::Label { .. } => {
                return Err(NotLowered::Fault("a statement where a value stands"));
            }
            Node::Sequence { .. } | Node::Match { .. } | Node::Jump { .. } => {}
        }
        Ok(())
    }

    /// A merge of the arms of a construct whose value goes onto the
    /// stack: its exit, and the work that opens it after the construct.
    fn merge(&mut self, expect: Expect) -> Result<Exit, NotLowered> {
        let point = self.point(self.leaves_of(expect))?;
        let laid = match expect {
            Expect::Laid(laid) => Some(laid),
            Expect::Own | Expect::Nothing => None,
        };
        self.work.push(Work::Open {
            point,
            slots: None,
            laid,
            height: self.made.len(),
        });
        Ok(Exit::Point(point))
    }

    fn statement(&mut self, node: Id<Node>, expect: Expect, exit: Exit) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        match copies.read(node) {
            Node::Bind { slot, value } => {
                let expected = match slot {
                    Some(slot) => self.expect_of_slot(slot)?,
                    None => Expect::Nothing,
                };
                self.work.push(Work::Bind(slot));
                self.work.push(Work::Lower(value, expected, Exit::Push));
            }
            Node::Join { function } => {
                let Node::Function { parameters, body } = copies.read(function) else {
                    return Err(NotLowered::Fault("a join point that is no function"));
                };
                self.targets.insert(
                    node,
                    Target::Join {
                        parameters,
                        body,
                        head: None,
                    },
                );
            }
            Node::Label { parameters, entry } => {
                let mut types = Vec::new();
                for &parameter in copies.items(parameters) {
                    if let Node::Local(slot) = copies.read(parameter)
                        && let Some(laid) = self.slot_laid(slot)?
                    {
                        types.extend_from_slice(&self.laids.get(laid).leaves);
                    }
                }
                let point = self.point(types)?;
                self.targets.insert(node, Target::Label { point });
                self.work.push(Work::Open {
                    point,
                    slots: Some(parameters),
                    laid: None,
                    height: self.made.len(),
                });
                self.work.push(Work::Lower(entry, expect, exit));
            }
            Node::Take {
                scrutinee,
                constructor,
                fields,
                others,
            } => {
                self.work.push(Work::Take {
                    constructor,
                    fields,
                    others,
                    expect,
                    exit,
                });
                self.work
                    .push(Work::Lower(scrutinee, Expect::Own, Exit::Push));
            }
            Node::Unwritten
            | Node::Erased
            | Node::Local(_)
            | Node::Number { .. }
            | Node::Items(_)
            | Node::Repeated { .. }
            | Node::Data(_)
            | Node::Tuple(_)
            | Node::Constructed { .. }
            | Node::Code(_)
            | Node::Field { .. }
            | Node::FieldAddress { .. }
            | Node::Call { .. }
            | Node::CallValue { .. }
            | Node::Function { .. }
            | Node::Sequence { .. }
            | Node::Match { .. }
            | Node::Arm { .. }
            | Node::Jump { .. } => {
                return Err(NotLowered::Fault("a statement of no statement form"));
            }
        }
        Ok(())
    }

    /// A tuple or a value of a constructor of the expected shape.
    fn record(
        &mut self,
        fields: &[Id<Node>],
        constructor: u32,
        expect: Expect,
    ) -> Result<(), NotLowered> {
        let laid = match expect {
            Expect::Laid(laid) => laid,
            Expect::Nothing => {
                self.work.push(Work::Gather {
                    count: fields.len(),
                    laid: None,
                });
                for &field in fields.iter().rev() {
                    self.work
                        .push(Work::Lower(field, Expect::Nothing, Exit::Push));
                }
                return Ok(());
            }
            Expect::Own => return Err(waits(Form::Record)),
        };
        let record = match &self.laids.get(laid).shape {
            Shaped::Record(_) => laid,
            Shaped::Variant { constructors, .. } => {
                let constructor = constructor as usize;
                let record = constructors
                    .get(constructor)
                    .ok_or(NotLowered::Fault("a constructor its type does not have"))?
                    .record;
                self.work.push(Work::Construct { laid, constructor });
                record
            }
            Shaped::Scalar | Shaped::Array { .. } => {
                return Err(NotLowered::Fault(
                    "a record where a scalar or an array stands",
                ));
            }
        };
        let Shaped::Record(parts) = &self.laids.get(record).shape else {
            return Err(NotLowered::Fault("a constructor of no record"));
        };
        if parts.len() != fields.len() {
            return Err(NotLowered::Fault(
                "a record of other fields than its layout",
            ));
        }
        let expected: Vec<Expect> = parts
            .iter()
            .map(|part| part.map_or(Expect::Nothing, |part| Expect::Laid(part.laid)))
            .collect();
        self.work.push(Work::Gather {
            count: fields.len(),
            laid: Some(record),
        });
        for (&field, expect) in fields.iter().zip(expected).rev() {
            self.work.push(Work::Lower(field, expect, Exit::Push));
        }
        Ok(())
    }

    /// The shape of each cell and the length of the array a node is
    /// expected to be.
    fn array_expected(&self, expect: Expect) -> Result<(Id<Laid>, u64), NotLowered> {
        let Expect::Laid(laid) = expect else {
            return Err(waits(Form::Record));
        };
        match self.laids.get(laid).shape {
            Shaped::Array { element, count, .. } => Ok((element, count)),
            Shaped::Scalar | Shaped::Record(_) | Shaped::Variant { .. } => {
                Err(NotLowered::Fault("a list where no array stands"))
            }
        }
    }

    /// An array of the expected shape, from each of its items.
    fn items(&mut self, items: &[Id<Node>], expect: Expect) -> Result<(), NotLowered> {
        if matches!(expect, Expect::Nothing) {
            self.work.push(Work::Gather {
                count: items.len(),
                laid: None,
            });
            for &item in items.iter().rev() {
                self.work
                    .push(Work::Lower(item, Expect::Nothing, Exit::Push));
            }
            return Ok(());
        }
        let (element, count) = self.array_expected(expect)?;
        if items.len() as u64 != count {
            return Err(NotLowered::Fault(
                "an array of another length than its type",
            ));
        }
        let Expect::Laid(laid) = expect else {
            return Err(waits(Form::Record));
        };
        self.work.push(Work::Gather {
            count: items.len(),
            laid: Some(laid),
        });
        for &item in items.iter().rev() {
            self.work
                .push(Work::Lower(item, Expect::Laid(element), Exit::Push));
        }
        Ok(())
    }

    /// The leaves of a variant from the record of its constructor.
    fn construct(&mut self, laid: Id<Laid>, constructor: usize) -> Result<(), NotLowered> {
        let record = self.take_one()?;
        let (mut writer, laids) = self.writer_and_shapes()?;
        let built = Built {
            constructor,
            leaves: record.leaves,
        };
        let leaves = given_leaves(&mut writer, laids, Some(laid), Given::Built(built));
        self.current = Some(writer.pause());
        self.push(leaves.map_err(NotLowered::Fault)?, Some(laid));
        Ok(())
    }

    /// The field of a record.
    fn select(&mut self, field: u32) -> Result<(), NotLowered> {
        let made = self.take_one()?;
        let laid = made
            .laid
            .ok_or(NotLowered::Fault("a field of a value of no shape"))?;
        let Shaped::Record(parts) = &self.laids.get(laid).shape else {
            return Err(NotLowered::Fault("a field of no record"));
        };
        let part = parts
            .get(field as usize)
            .ok_or(NotLowered::Fault("a field its record does not have"))?;
        match *part {
            Some(part) => {
                let count = self.laids.get(part.laid).leaves.len();
                let leaves = made
                    .leaves
                    .get(part.start..part.start + count)
                    .ok_or(NotLowered::Fault("a field past the leaves of its record"))?
                    .to_vec();
                self.push(leaves, Some(part.laid));
            }
            None => self.push(Vec::new(), None),
        }
        Ok(())
    }

    /// A call of a declared function: its row, or its C symbol, given
    /// its arguments in the program; or the bytes of a text, whose
    /// address it is.
    fn call(
        &mut self,
        declared: Id<luminus_copies::Declared>,
        arguments: &[Id<Node>],
        expect: Expect,
    ) -> Result<Option<Vec<u8>>, NotLowered> {
        let copies = self.around.copies;
        let refused = |form| NotLowered::Waits {
            form,
            declared: Some(declared),
        };
        let given: Vec<Id<Node>> = arguments
            .iter()
            .copied()
            .filter(|&argument| copies.read(argument) != Node::Erased)
            .collect();
        let (prototype, operands) = match self.around.runs.get(declared.index()) {
            Some(Runs::Row(Row::TextAddress)) => {
                let [text] = given[..] else {
                    return Err(NotLowered::Fault("a text address of other than one text"));
                };
                return text_bytes(copies, text).map(Some);
            }
            Some(Runs::Exit(symbol)) => {
                let [status] = given[..] else {
                    return Err(NotLowered::Fault("an exit of other than one status"));
                };
                self.work.push(Work::End { symbol: *symbol });
                let word = self.laids.of_c(&luminus_copies::CType::Number {
                    bytes: 8,
                    signed: false,
                })?;
                self.work
                    .push(Work::Lower(status, Expect::Laid(word), Exit::Push));
                return Ok(None);
            }
            Some(Runs::Instruction {
                row,
                prototype,
                types,
                symbol,
                ..
            }) if let Some(access) = Access::of(*row) => {
                let layout = types.first().copied().flatten().ok_or(NotLowered::Fault(
                    "an access of memory at a type of no layout",
                ))?;
                let element = self.laids.of_layout(copies.layouts(), layout)?;
                let laid = match expect {
                    Expect::Laid(laid) => Some(laid),
                    Expect::Own | Expect::Nothing => self.result_laid(prototype.result())?,
                };
                if given.len() != prototype.parameters().len() {
                    return Err(refused(Form::ArgumentsUnpaired));
                }
                self.work.push(Work::Memory {
                    access,
                    layout,
                    element,
                    arguments: given.len(),
                    laid,
                    symbol: *symbol,
                });
                let last = given.len().checked_sub(1);
                for (place, &argument) in given.iter().enumerate().rev() {
                    let expect = if access.writes() && Some(place) == last {
                        Expect::Laid(element)
                    } else {
                        Expect::Laid(self.laids.of_c(&prototype.parameters()[place])?)
                    };
                    self.work.push(Work::Lower(argument, expect, Exit::Push));
                }
                return Ok(None);
            }
            Some(Runs::Instruction {
                prototype, keys, ..
            }) => {
                let (operands, keys) =
                    placed(copies, arguments, keys, prototype.parameters().len())
                        .map_err(refused)?;
                let laid = self.result_laid(prototype.result())?;
                self.work.push(Work::Instruction {
                    declared: declared.index(),
                    arguments: operands.len(),
                    keys,
                    laid,
                });
                (prototype, operands)
            }
            Some(Runs::Row(_)) => return Err(NotLowered::Fault("a row as no call")),
            Some(Runs::Call {
                symbol,
                prototype,
                kept,
            }) => {
                if given.len() != prototype.parameters().len() {
                    return Err(refused(Form::ArgumentsUnpaired));
                }
                let laid = self.result_laid(prototype.result())?;
                self.work.push(Work::Call {
                    symbol: *symbol,
                    arguments: given.len(),
                    kept: *kept,
                    laid,
                });
                (prototype, given)
            }
            Some(Runs::NoPrototype) => return Err(refused(Form::NoPrototype)),
            Some(Runs::NoRow) | None => return Err(refused(Form::NoRow)),
        };
        let mut expected = Vec::with_capacity(prototype.parameters().len());
        for c_type in prototype.parameters() {
            expected.push(Expect::Laid(self.laids.of_c(c_type)?));
        }
        for (&argument, expect) in operands.iter().zip(expected).rev() {
            self.work.push(Work::Lower(argument, expect, Exit::Push));
        }
        Ok(None)
    }

    fn result_laid(
        &mut self,
        result: Option<&luminus_copies::CType>,
    ) -> Result<Option<Id<Laid>>, NotLowered> {
        result.map(|c_type| self.laids.of_c(c_type)).transpose()
    }

    /// A call of a copy: its arguments in the program, each the shape of
    /// the callee's binder it fills.
    fn call_copy(&mut self, callee: Id<Copy>, arguments: &[Id<Node>]) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let function = *self
            .around
            .functions
            .get(&callee)
            .ok_or(NotLowered::Fault("a call of a copy with no function"))?;
        let called = copies.copy(callee);
        let given: Vec<Id<Node>> = arguments
            .iter()
            .copied()
            .filter(|&argument| copies.read(argument) != Node::Erased)
            .collect();
        if given.len() != called.parameters() as usize {
            return Err(NotLowered::Fault(
                "a call of other arguments than the callee's binders",
            ));
        }
        let frame = copies.frame(callee);
        let mut expected = Vec::with_capacity(given.len());
        for place in 0..given.len() {
            expected.push(match frame.get(place).copied().flatten() {
                Some(layout) => Expect::Laid(self.laids.of_layout(copies.layouts(), layout)?),
                None => Expect::Nothing,
            });
        }
        let laid = called
            .result()
            .map(|layout| self.laids.of_layout(copies.layouts(), layout))
            .transpose()?;
        self.work.push(Work::CallCopy {
            function,
            arguments: given.len(),
            laid,
        });
        for (&argument, expect) in given.iter().zip(expected).rev() {
            self.work.push(Work::Lower(argument, expect, Exit::Push));
        }
        Ok(())
    }

    /// A `match`: the arm of each constructor, in place where one arm
    /// takes every constructor, else a switch to a block for each arm.
    fn branch(&mut self, arms: List, expect: Expect, exit: Exit) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let scrutinee = self.scrutinee()?;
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
        self.cases(&scrutinee, written, expect, exit)
    }

    /// A case taken apart in a sequence: the rest of the sequence on the
    /// path of `constructor`, and each arm of `others` to the sequence's
    /// exit.
    fn take_apart(
        &mut self,
        constructor: u32,
        fields: List,
        others: List,
        expect: Expect,
        exit: Exit,
    ) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let scrutinee = self.scrutinee()?;
        let mut written = vec![(Some(constructor), fields, None)];
        for &arm in copies.items(others) {
            let Node::Arm {
                constructor,
                fields,
                body,
            } = copies.read(arm)
            else {
                return Err(NotLowered::Fault("a case taken apart with no arm"));
            };
            written.push((constructor, fields, Some(body)));
        }
        self.cases(&scrutinee, written, expect, exit)
    }

    fn scrutinee(&mut self) -> Result<Scrutinee, NotLowered> {
        let made = self.take_one()?;
        let laid = made
            .laid
            .ok_or(NotLowered::Fault("a value taken apart of no shape"))?;
        Ok(Scrutinee {
            leaves: made.leaves,
            laid,
        })
    }

    /// The arms of a value taken apart: each its constructor, none for
    /// every other, its fields and its body, none for the rest of the
    /// sequence, which waits under this work.
    fn cases(
        &mut self,
        scrutinee: &Scrutinee,
        arms: Vec<(Option<u32>, List, Option<Id<Node>>)>,
        expect: Expect,
        exit: Exit,
    ) -> Result<(), NotLowered> {
        let (kind, count) = match &self.laids.get(scrutinee.laid).shape {
            Shaped::Variant { kind, constructors } => (Some(*kind), constructors.len()),
            Shaped::Record(_) => (None, 1),
            Shaped::Scalar | Shaped::Array { .. } => {
                return Err(NotLowered::Fault("a scalar or an array taken apart"));
            }
        };
        // The arm each constructor takes.
        let arm_of: Vec<Option<usize>> = (0..count)
            .map(|constructor| {
                let own = arms
                    .iter()
                    .position(|arm| arm.0 == u32::try_from(constructor).ok());
                own.or_else(|| arms.iter().position(|arm| arm.0.is_none()))
            })
            .collect();
        let mut taken: Vec<usize> = arm_of.iter().flatten().copied().collect();
        taken.sort_unstable();
        taken.dedup();
        let height = self.made.len();
        let body_of = |arm: &(Option<u32>, List, Option<Id<Node>>), exit| {
            arm.2.map(|body| (body, expect, exit))
        };
        if let [one] = taken[..] {
            self.work.push(Work::Arm {
                block: None,
                scrutinee: scrutinee.clone(),
                constructor: arms[one].0,
                fields: arms[one].1,
                body: body_of(&arms[one], exit),
                height,
            });
            return Ok(());
        }
        let Some(kind) = kind else {
            return Err(NotLowered::Fault("a record taken apart by several arms"));
        };
        let (value, numbers) = match kind {
            Kind::Tagged => (
                scrutinee.leaves.first().copied(),
                (0..count)
                    .map(|constructor| constructor as u128)
                    .collect::<Vec<_>>(),
            ),
            Kind::Niche { leaf, held, low } => (
                scrutinee.leaves.get(leaf).copied(),
                (0..count)
                    .map(|constructor| match constructor.cmp(&held) {
                        std::cmp::Ordering::Less => low + constructor as u128,
                        std::cmp::Ordering::Equal => u128::MAX,
                        std::cmp::Ordering::Greater => low + constructor as u128 - 1,
                    })
                    .collect(),
            ),
            Kind::Untagged => return Err(waits(Form::UntaggedMatch)),
        };
        let value = value.ok_or(NotLowered::Fault("a variant with no leaf to read"))?;
        // Where the arms go on: the stack's value meets after them.
        let exit = if exit == Exit::Push {
            self.merge(expect)?
        } else {
            exit
        };
        let paused = self
            .current
            .take()
            .ok_or(NotLowered::Fault("a match where no path goes"))?;
        let mut writer = self.builder.resume(paused);
        // A niche at an address is read as its number.
        let value = if writer.machine_type(value) == MachineType::Address {
            writer.number_of_address(value)
        } else {
            value
        };
        let machine_type = writer.machine_type(value);
        let mut blocks: Vec<Option<crate::code::Reserved>> = arms.iter().map(|_| None).collect();
        let mut block_of: Vec<Option<Id<Block>>> = vec![None; arms.len()];
        for &arm in &taken {
            let reserved = writer.reserve(&[]);
            block_of[arm] = Some(reserved.block());
            blocks[arm] = Some(reserved);
        }
        // The default: the arm of the niche's held constructor, else the
        // arm of the last constructor.
        let default_constructor = match kind {
            Kind::Niche { held, .. } if arm_of.get(held).copied().flatten().is_some() => held,
            Kind::Tagged | Kind::Niche { .. } | Kind::Untagged => arm_of
                .iter()
                .rposition(Option::is_some)
                .ok_or(NotLowered::Fault("a match of no arm"))?,
        };
        let default_arm = arm_of[default_constructor].ok_or(NotLowered::Fault("no default arm"))?;
        let default = block_of[default_arm].ok_or(NotLowered::Fault("no default block"))?;
        let mut cases = Vec::new();
        for (constructor, arm) in arm_of.iter().enumerate() {
            let Some(arm) = arm else { continue };
            let Some(block) = block_of[*arm] else {
                continue;
            };
            if block == default || numbers[constructor] == u128::MAX {
                continue;
            }
            cases.push((number_bits(numbers[constructor], machine_type)?, block));
        }
        writer.switch(value, &cases, default);
        // The arm of no body goes on with the rest of the sequence, under
        // this work: it opens after every other arm has ended.
        let order = (0..arms.len())
            .filter(|&place| arms[place].2.is_none())
            .chain(
                (0..arms.len())
                    .rev()
                    .filter(|&place| arms[place].2.is_some()),
            );
        for place in order {
            let arm = &arms[place];
            let Some(block) = blocks[place].take() else {
                continue;
            };
            self.work.push(Work::Arm {
                block: Some(block),
                scrutinee: scrutinee.clone(),
                constructor: arm.0,
                fields: arm.1,
                body: body_of(arm, exit),
                height,
            });
        }
        Ok(())
    }

    /// Opens an arm's block, or goes on in place, and binds its fields.
    fn arm(
        &mut self,
        block: Option<crate::code::Reserved>,
        scrutinee: &Scrutinee,
        constructor: Option<u32>,
        fields: List,
        body: Option<(Id<Node>, Expect, Exit)>,
        height: usize,
    ) -> Result<(), NotLowered> {
        if let Some(block) = block {
            if self.current.is_some() {
                return Err(NotLowered::Fault("an arm opened while a path goes on"));
            }
            self.made.truncate(height);
            let writer = self.builder.open(block);
            self.current = Some(writer.pause());
        }
        if let Some(constructor) = constructor {
            self.bind_fields(scrutinee, constructor as usize, fields)?;
        }
        if let Some((body, expect, exit)) = body {
            self.work.push(Work::Lower(body, expect, exit));
        }
        Ok(())
    }

    /// Binds each field of a constructor to its slot, from the leaves of
    /// the value that holds it.
    fn bind_fields(
        &mut self,
        scrutinee: &Scrutinee,
        constructor: usize,
        fields: List,
    ) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let shaped = self.laids.get(scrutinee.laid);
        let (record, slots): (Id<Laid>, Option<Vec<usize>>) = match &shaped.shape {
            Shaped::Variant { constructors, .. } => {
                let found = constructors.get(constructor).ok_or(NotLowered::Fault(
                    "an arm of a constructor its type does not have",
                ))?;
                (found.record, Some(found.slots.clone()))
            }
            Shaped::Record(_) => (scrutinee.laid, None),
            Shaped::Scalar | Shaped::Array { .. } => {
                return Err(NotLowered::Fault("fields of a scalar or an array"));
            }
        };
        let Shaped::Record(parts) = &self.laids.get(record).shape else {
            return Err(NotLowered::Fault("a constructor of no record"));
        };
        let parts = parts.clone();
        for (&field, part) in copies.items(fields).iter().zip(&parts) {
            let Node::Local(slot) = copies.read(field) else {
                continue;
            };
            let Some(part) = part else {
                return Err(NotLowered::Fault("a field of no byte bound to a slot"));
            };
            let count = self.laids.get(part.laid).leaves.len();
            let mut leaves = Vec::with_capacity(count);
            for place in part.start..part.start + count {
                let slot_place = match &slots {
                    Some(slots) => *slots
                        .get(place)
                        .ok_or(NotLowered::Fault("a field past its record"))?,
                    None => place,
                };
                leaves.push(
                    *scrutinee
                        .leaves
                        .get(slot_place)
                        .ok_or(NotLowered::Fault("a field past the leaves of its value"))?,
                );
            }
            let place = self
                .held
                .get_mut(slot.0 as usize)
                .ok_or(NotLowered::Fault("a slot outside its frame"))?;
            *place = Some(Made {
                leaves,
                laid: Some(part.laid),
            });
        }
        Ok(())
    }

    /// The arguments of a jump, each the shape of the binder it fills.
    fn jump_arguments(
        &mut self,
        target: Id<Node>,
        arguments: List,
        expect: Expect,
        exit: Exit,
    ) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let parameters = match self.targets.get(&target) {
            Some(Target::Join { parameters, .. }) => *parameters,
            Some(Target::Label { .. }) => {
                let Node::Label { parameters, .. } = copies.read(target) else {
                    return Err(NotLowered::Fault("a label of no label"));
                };
                parameters
            }
            None => return Err(NotLowered::Fault("a jump to no join point in scope")),
        };
        let parameters = copies.items(parameters);
        let arguments = copies.items(arguments);
        if parameters.len() != arguments.len() {
            return Err(NotLowered::Fault(
                "a jump of other arguments than its binders",
            ));
        }
        let mut lowered = Vec::new();
        for (&parameter, &argument) in parameters.iter().zip(arguments) {
            if let Node::Local(slot) = copies.read(parameter) {
                lowered.push((argument, self.expect_of_slot(slot)?));
            }
        }
        self.work.push(Work::Jump {
            target,
            count: lowered.len(),
            expect,
            exit,
        });
        for (argument, expect) in lowered.into_iter().rev() {
            self.work.push(Work::Lower(argument, expect, Exit::Push));
        }
        Ok(())
    }

    /// A jump: the entry of a loop, which makes its head and runs its
    /// body; a turn, back to the head; or to a label.
    fn jump(
        &mut self,
        target: Id<Node>,
        count: usize,
        expect: Expect,
        exit: Exit,
    ) -> Result<(), NotLowered> {
        let given = leaves(self.take(count)?);
        match self.targets.get_mut(&target) {
            Some(Target::Join {
                head: Some(head), ..
            }) => {
                let head = *head;
                let writer = self.writer()?;
                writer.jump(head, &given);
                Ok(())
            }
            Some(Target::Join {
                parameters,
                body,
                head,
            }) => {
                let (parameters, body) = (*parameters, *body);
                let paused = self
                    .current
                    .take()
                    .ok_or(NotLowered::Fault("a loop entered where no path goes"))?;
                let mut writer = self.builder.resume(paused);
                let types: Vec<MachineType> = given
                    .iter()
                    .map(|&leaf| writer.machine_type(leaf))
                    .collect();
                let reserved = writer.reserve(&types);
                let block = reserved.block();
                *head = Some(block);
                writer.jump(block, &given);
                let writer = self.builder.open(reserved);
                let values = writer.parameters();
                self.current = Some(writer.pause());
                self.bind_parameters(parameters, &values.iter().collect::<Vec<_>>())?;
                self.work.push(Work::Lower(body, expect, exit));
                Ok(())
            }
            Some(Target::Label { point }) => {
                let point = *point;
                self.jump_to_point(point, &given)
            }
            None => Err(NotLowered::Fault("a jump to no join point in scope")),
        }
    }

    /// Binds the parameters of a loop or a label, each a slot or erased,
    /// to the values of its block.
    fn bind_parameters(
        &mut self,
        parameters: List,
        values: &[Id<Value>],
    ) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let mut at = 0;
        for &parameter in copies.items(parameters) {
            let Node::Local(slot) = copies.read(parameter) else {
                continue;
            };
            let laid = self.slot_laid(slot)?;
            let count = laid.map_or(0, |laid| self.laids.get(laid).leaves.len());
            let leaves = values
                .get(at..at + count)
                .ok_or(NotLowered::Fault("a binder past its block's parameters"))?
                .to_vec();
            at += count;
            let place = self
                .held
                .get_mut(slot.0 as usize)
                .ok_or(NotLowered::Fault("a slot outside its frame"))?;
            *place = Some(Made { leaves, laid });
        }
        Ok(())
    }

    /// Opens a join point some jump reached, and binds its parameters or
    /// gives them as the value; where none reached it, the path has ended.
    fn open(
        &mut self,
        point: usize,
        slots: Option<List>,
        laid: Option<Id<Laid>>,
        height: usize,
    ) -> Result<(), NotLowered> {
        if self.current.is_some() {
            return Err(NotLowered::Fault(
                "a join point opened while a path goes on",
            ));
        }
        self.made.truncate(height);
        let found = self
            .points
            .get_mut(point)
            .ok_or(NotLowered::Fault("a join point not made"))?;
        let Some(reserved) = found.reserved.take() else {
            return Ok(());
        };
        let writer = self.builder.open(reserved);
        let values: Vec<Id<Value>> = writer.parameters().iter().collect();
        self.current = Some(writer.pause());
        match slots {
            Some(slots) => self.bind_parameters(slots, &values),
            None => {
                self.push(values, laid);
                Ok(())
            }
        }
    }
}
