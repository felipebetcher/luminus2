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
//! it is a turn: every turn jumps to one block, the one end of the turns,
//! which jumps back to the head, so the loop has one latch, as LLVM's
//! passes over loops ask (`code_form.md`, 3, item 2). **A label** is the rest of
//! the sequence after it, entered by the jumps that end its entry; a
//! path of the entry that ends in no such jump gives the sequence's
//! value, as one that leaves the loop does.
//!
//! **The stack** (`language/library.md`, The stack): a sequence, an
//! arm's body, a loop's body and the function's body are each a scope. A
//! cell made in a scope, of a local with an address or of `alloca`, lives
//! to its end, so a return while a scope that holds one is open makes no
//! tail call: the callee may read the cell (`compilation.md`, Control).
//! The first cell of `alloca` in a scope saves the stack pointer before
//! it, and every way out of the scope sets it back: its end, a turn of a
//! loop bound outside it, a jump to a join point made outside it, a
//! return. The copies write no end of a scope: it is where the walk
//! leaves the node.
//!
//! **A match** reads the tag, or the leaf of the niche, and jumps: a
//! switch, the cases of the constructors of one arm going to its block;
//! with no default where every constructor has one, the tag holding no
//! other number. Fields are bound from the leaves of
//! the scrutinee, which every arm reads in scope; a projection is no
//! instruction. A match of a call's result where the call returns
//! continues in the callee's ends where the code form can, with no tag
//! and no switch (`code/builder/in_place.rs`). **An access of memory**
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
use crate::code::declarations::Symbol;
use crate::code::function::Value;
use crate::code::{BlockWriter, FunctionBuilder, MachineType};
use crate::lower::arms::{self, WrittenArm, arm_of};
use crate::lower::built::{Built, Given, bits, given_leaves, number_of};
use crate::lower::calls;
use crate::lower::constructions;
use crate::lower::facts;
use crate::lower::held::{self, Own};
use crate::lower::image;
use crate::lower::laid::{Laid, Laids};
use crate::lower::memory::{self, Access, Cell};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use crate::lower::rows;
use crate::lower::runs::Runs;
use crate::lower::scopes::Scopes;
use crate::lower::threads;
use crate::lower::work::{
    Around, Callee as Called, Exit, Expect, Made, Point, Scrutinee, Target, Values, Work, leaves,
};
use luminus_copies::{Callee, Copy, List, Node, Slot};
use luminus_structures::{Id, Map};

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
    copy_id: Id<Copy>,
    builder: FunctionBuilder<'program>,
    current: Option<Paused>,
    held: Vec<Option<Made>>,
    /// Whether each slot is a parameter of a loop or of a label, which
    /// an assumption does not name (`facts.rs`).
    carried: Vec<bool>,
    made: Values,
    work: Vec<Work>,
    points: Vec<Point>,
    targets: Map<Id<Node>, Target>,
    /// The stack pointer saved in each block open, from the outermost:
    /// none where no cell of the stack was made in it yet.
    scopes: Scopes,
    own: Own,
}

impl<'a, 'program> Walk<'a, 'program> {
    /// The walk of a body of a copy into its function, whose entry's
    /// parameters are the leaves of the slots it binds, in order: the
    /// copy's binders in the program, or those of a function written in
    /// its body; but a binder given back in place, which is at its offset
    /// in the result's block (`held::in_place`).
    pub(super) fn new(
        around: &'a Around<'a>,
        laids: &'a mut Laids,
        (copy_id, bound, in_place): (Id<Copy>, &[Slot], &[(Slot, u64)]),
        builder: FunctionBuilder<'program>,
        entry: crate::code::Reserved,
    ) -> Result<Self, NotLowered> {
        let copy = around.copies.copy(copy_id);
        let slots =
            usize::try_from(copy.slots()).map_err(|_| NotLowered::Fault("a frame too large"))?;
        let mut walk = Self {
            around,
            laids,
            copy_id,
            builder,
            current: None,
            held: (0..slots).map(|_| None).collect(),
            carried: vec![false; slots],
            made: Values::default(),
            work: Vec::new(),
            points: Vec::new(),
            targets: Map::default(),
            scopes: Scopes::default(),
            own: Own::of(&[], &[]),
        };
        let writer = walk.builder.open(entry);
        let parameters = writer.parameters();
        walk.current = Some(writer.pause());
        walk.own = Own::of(walk.builder.held(), &parameters.iter().collect::<Vec<_>>());
        let mut at = walk.own.first_binder();
        for &slot in bound {
            let laid = walk.slot_laid(slot)?;
            if let Some(&(_, offset)) = in_place.iter().find(|(given, _)| *given == slot) {
                let block = walk
                    .own
                    .returned()
                    .ok_or(NotLowered::Fault("no result's block"))?;
                let leaves = vec![walk.write(|writer| writer.offset(block, offset))?];
                walk.held[slot.0 as usize] = Some(Made { leaves, laid });
                continue;
            }
            let count = laid.map_or(0, |laid| walk.laids.get(laid).leaves.len());
            let leaves = (at..at + count)
                .map(|place| {
                    parameters
                        .get(place)
                        .ok_or(NotLowered::Fault("a binder past the entry"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            at += count;
            *walk
                .held
                .get_mut(slot.0 as usize)
                .ok_or(NotLowered::Fault("a binder past the frame"))? = Some(Made { leaves, laid });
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
        body: Id<Node>,
        expect: Option<Id<Laid>>,
        exit_by_return: bool,
    ) -> Result<Ran<'program>, NotLowered> {
        let expect = expect.map_or(Expect::Nothing, Expect::Laid);
        let exit = if exit_by_return {
            Exit::Return
        } else {
            Exit::Push
        };
        self.scoped(body, expect, exit);
        while let Some(next) = self.work.pop() {
            let opens = matches!(
                next,
                Work::Open { .. }
                    | Work::Arm { block: Some(_), .. }
                    | Work::OpenScope
                    | Work::CloseScope
            );
            if self.current.is_none() && !opens {
                continue;
            }
            self.step(next)?;
        }
        let last = if exit_by_return || self.current.is_none() {
            None
        } else {
            Some(
                self.made
                    .take_one()
                    .map(|made| made.leaves)
                    .unwrap_or_default(),
            )
        };
        Ok(Ran {
            builder: self.builder,
            open: self.current,
            last,
        })
    }

    fn writer(&mut self) -> Result<BlockWriter<'_, 'program>, NotLowered> {
        let paused = self.paused()?;
        Ok(self.builder.resume(paused))
    }

    /// Writes where the path goes, which goes on after.
    fn write<T>(
        &mut self,
        write: impl FnOnce(&mut BlockWriter<'_, 'program>) -> T,
    ) -> Result<T, NotLowered> {
        let mut writer = self.writer()?;
        let written = write(&mut writer);
        self.current = Some(writer.pause());
        Ok(written)
    }

    /// Writes where the path goes, which goes on after, with the shapes
    /// laid and the function's own blocks.
    fn split<T>(
        &mut self,
        write: impl FnOnce(&mut BlockWriter<'_, 'program>, &Laids, &Own) -> T,
    ) -> Result<T, NotLowered> {
        let paused = self.paused()?;
        let mut writer = self.builder.resume(paused);
        let written = write(&mut writer, self.laids, &self.own);
        self.current = Some(writer.pause());
        Ok(written)
    }

    /// The block the held value made next goes into, where it goes into
    /// one: the block the function gives its result back in, the place
    /// of a field in a held value being built, or the block arms meet
    /// in. The end of a scope stands between a sequence's value and
    /// where it goes, and moves no value.
    fn destination(&self) -> Option<Id<Value>> {
        let next = self
            .work
            .iter()
            .rev()
            .find(|work| !matches!(work, Work::CloseScope))?;
        if let Work::Into { at, .. } = *next {
            return Some(at);
        }
        let Work::Exit(exit) = *next else {
            return None;
        };
        match exit {
            Exit::Return => self.own.returned(),
            Exit::Point(point) => self.points.get(point)?.into.map(|(at, _)| at),
            Exit::Push => None,
        }
    }

    /// A held value made by `make`, in the block it goes into, where it
    /// goes into one.
    fn made_held(
        &mut self,
        laid: Id<Laid>,
        make: impl FnOnce(
            &mut FunctionBuilder<'program>,
            Paused,
            &Laids,
            Option<Id<Value>>,
        ) -> Result<(Paused, Id<Value>), NotLowered>,
    ) -> Result<(), NotLowered> {
        let into = self.destination();
        let paused = self.paused()?;
        let (paused, block) = make(&mut self.builder, paused, self.laids, into)?;
        self.current = Some(paused);
        self.made.push(vec![block], Some(laid));
        Ok(())
    }

    /// The arguments of a call whose result is a block of these bytes
    /// and alignment, where it is one, and that block, first among them
    /// (`held.rs`).
    fn with_result(
        &mut self,
        given: Vec<Id<Value>>,
        result: Option<(u64, u32)>,
    ) -> Result<held::Called, NotLowered> {
        let into = self.destination();
        self.write(|writer| held::with_result(writer, given, result, into))
    }

    /// The path where it goes, taken to be written on: the caller puts
    /// it back where the path goes on.
    fn paused(&mut self) -> Result<Paused, NotLowered> {
        self.current
            .take()
            .ok_or(NotLowered::Fault("a value made where no path goes"))
    }

    fn step(&mut self, next: Work) -> Result<(), NotLowered> {
        match next {
            Work::Lower(node, expect, exit) => self.lower(node, expect, exit),
            Work::OpenScope => {
                self.scopes.open();
                Ok(())
            }
            Work::CloseScope => {
                if let (Some(saved), Some(_)) = (self.scopes.close()?, &self.current) {
                    self.write(|writer| writer.stack_restore(saved))?;
                }
                Ok(())
            }
            Work::Statement(node, expect, exit) => self.statement(node, expect, exit),
            Work::Exit(exit) => {
                let made = self.made.take_one()?;
                self.exit(made, exit)
            }
            Work::Bind(slot) => {
                let made = self.made.take_one()?;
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
                callee,
                arguments,
                kept,
                laid,
            } => self.call(callee, arguments, kept, laid),
            Work::Thread {
                declared,
                arguments,
                laid,
            } => {
                let Some(Runs::Thread(thread)) = self.around.runs.get(declared) else {
                    return Err(NotLowered::Fault("a thread of no row of threads"));
                };
                let given = leaves(self.made.take(arguments)?);
                let paused = self.paused()?;
                let (paused, made) =
                    threads::call(&mut self.builder, paused, self.laids, thread, &given)?;
                self.current = Some(paused);
                self.give(made, laid)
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
                let given = leaves(self.made.take(arguments)?);
                let made =
                    self.write(|writer| rows::instruction(writer, *row, prototype, &given, &keys));
                self.give(made?.map_err(NotLowered::Fault)?, laid)
            }
            Work::Memory {
                access,
                cell,
                arguments,
                laid,
                symbol,
            } => self.memory((access, symbol), cell, arguments, laid),
            Work::End { symbol } => {
                let status = self.made.take_one()?.leaves;
                calls::end(self.writer()?, symbol, &status)
            }
            Work::Assume { fact, count } => {
                let values = leaves(self.made.take(count)?);
                let copies = self.around.copies;
                self.write(|writer| facts::assume(writer, copies, fact, &values))?
            }
            Work::Gather { count, laid } => {
                let gathered = leaves(self.made.take(count)?);
                self.made.push(gathered, laid);
                Ok(())
            }
            Work::Build {
                laid,
                constructor,
                count,
                block,
            } => {
                let fields: Vec<_> = self
                    .made
                    .take(count)?
                    .into_iter()
                    .map(|made| made.leaves)
                    .collect();
                self.made_held(laid, |builder, paused, laids, _| {
                    let made = (laid, constructor);
                    held::build(builder, paused, laids, made, &fields, block).map(|p| (p, block))
                })
            }
            Work::Into { at, laid, kept } => {
                let made = self.made.take_one()?;
                self.split(|writer, laids, _| {
                    held::put_in(writer, laids, laid, &made.leaves, at)
                })??;
                self.made
                    .push(if kept { vec![at] } else { Vec::new() }, Some(laid));
                Ok(())
            }
            Work::Repeat { count, laid } => {
                let item = self.made.take_one()?.leaves;
                let laid = match laid {
                    Expect::Laid(laid) => Some(laid),
                    Expect::Own | Expect::Nothing => None,
                };
                if let Some(laid) = laid.filter(|&laid| self.laids.held(laid).is_some()) {
                    return self.made_held(laid, |builder, paused, laids, into| {
                        held::fill(builder, paused, laids, laid, &item, into)
                    });
                }
                let count = usize::try_from(count).map_err(|_| waits(Form::Memory))?;
                self.made.push(item.repeat(count), laid);
                Ok(())
            }
            Work::Construct { laid, constructor } => self.construct(laid, constructor),
            Work::Select { field } => self.select(field),
            Work::Keep { count, kept } => {
                let mut parts = self.made.take(count)?;
                if kept >= parts.len() {
                    return Err(NotLowered::Fault("a field past the parts written"));
                }
                self.made.push_made(parts.swap_remove(kept));
                Ok(())
            }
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

    /// A call: its result of the shape `laid`, a held one given back in
    /// the block it goes into, kept where `kept` says.
    fn call(
        &mut self,
        callee: Called,
        arguments: usize,
        kept: bool,
        laid: Option<Id<Laid>>,
    ) -> Result<(), NotLowered> {
        let given = leaves(self.made.take(arguments)?);
        let (code, result) = match callee {
            Called::Code(_) => {
                let [code] = leaves(vec![self.made.take_one()?])[..] else {
                    return Err(NotLowered::Fault("a function value of other than one word"));
                };
                (Some(code), self.laids.block(laid)?)
            }
            Called::Symbol(_) | Called::Copy(..) => (None, self.laids.block(laid)?),
        };
        let (given, block) = match callee {
            Called::Copy(_, Some(block)) => ([vec![block], given].concat(), Some(block)),
            Called::Copy(_, None) | Called::Symbol(_) | Called::Code(_) => {
                self.with_result(given, result)?
            }
        };
        let results: Vec<Id<Value>> = self.write(|writer| match (callee, code) {
            (Called::Symbol(symbol), _) => writer.call_symbol(symbol, &given).iter().collect(),
            (Called::Code(c_type), Some(code)) => {
                writer.call_code(code, c_type, &given).iter().collect()
            }
            (Called::Copy(function, _), _) => writer.call(function, &given).iter().collect(),
            (Called::Code(_), None) => Vec::new(),
        })?;
        let results = block.map_or(results, |block| vec![block]);
        if kept {
            self.made.push(results, laid);
        } else {
            self.made.push(Vec::new(), None);
        }
        Ok(())
    }

    /// An access of memory: the leaves it gives, laid at its result.
    fn memory(
        &mut self,
        (access, symbol): (Access, Option<Id<Symbol>>),
        cell: Cell,
        arguments: usize,
        laid: Option<Id<Laid>>,
    ) -> Result<(), NotLowered> {
        let given = leaves(self.made.take(arguments)?);
        // A cell lives to the end of the block it is made in. The first
        // cell of the stack of a block saves the stack pointer there,
        // which every way out of the block restores.
        if matches!(access, Access::Cell | Access::Stack)
            && self.scopes.cell(matches!(access, Access::Stack))?
        {
            let saved = self.write(|writer| writer.stack_save())?;
            self.scopes.save(saved);
        }
        let paused = self.paused()?;
        let (paused, results) = memory::access(
            &mut self.builder,
            paused,
            self.laids,
            (access, cell),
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
        self.made.push(
            results.map_err(NotLowered::Fault)?,
            laid.filter(|_| !access.writes()),
        );
        Ok(())
    }

    /// Gives a value to its exit.
    fn exit(&mut self, made: Made, exit: Exit) -> Result<(), NotLowered> {
        match exit {
            Exit::Push => {
                self.made.push_made(made);
                Ok(())
            }
            Exit::Return => {
                // A cell ends at the `}` of its block, after a call there
                // comes back, so the call may read it: while a block that
                // holds one is open, no call is in tail position
                // (`compilation.md`, Control).
                let cells_live = self.scopes.cells_live();
                self.restore_to(0)?;
                let given = self.split(|writer, _, own| own.give(writer, made.leaves))?;
                let writer = self.writer()?;
                if cells_live {
                    writer.give_with_cells_live(&given);
                } else {
                    writer.give(&given);
                }
                Ok(())
            }
            Exit::Point(point) => self.jump_to_point(point, &made.leaves),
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
                let exit = if takes {
                    self.merge(expect, exit)?
                } else {
                    exit
                };
                self.work.push(Work::CloseScope);
                self.work.push(Work::Lower(result, expect, exit));
                for &statement in statements.iter().rev() {
                    self.work.push(Work::Statement(statement, expect, exit));
                }
                self.work.push(Work::OpenScope);
                return Ok(());
            }
            Node::Match { scrutinee, arms } => {
                if let Some(arm) = self.arm_in_place(scrutinee, arms)? {
                    let (fields, body) = arm;
                    self.work.push(Work::Lower(body, expect, exit));
                    self.bind_parts(scrutinee, fields)?;
                    return Ok(());
                }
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
            | Node::Label { .. }
            | Node::Assume { .. } => {}
        }
        if exit != Exit::Push {
            self.work.push(Work::Exit(exit));
        }
        match read {
            Node::Erased => self.made.push(Vec::new(), None),
            Node::Local(slot) => {
                let held = self
                    .held
                    .get(slot.0 as usize)
                    .and_then(Option::as_ref)
                    .ok_or(NotLowered::Fault("a slot read before it is bound"))?;
                let (leaves, laid) = (held.leaves.clone(), held.laid);
                if matches!(expect, Expect::Nothing) {
                    self.made.push(Vec::new(), None);
                } else {
                    self.made.push(leaves, laid);
                }
            }
            Node::Number {
                negative,
                magnitude,
            } => match expect {
                Expect::Nothing => self.made.push(Vec::new(), None),
                Expect::Own => return Err(waits(Form::NumberOfNoWidth)),
                Expect::Laid(laid) => {
                    let [machine_type] = self.laids.get(laid).leaves[..] else {
                        return Err(NotLowered::Fault("a number of no scalar"));
                    };
                    let bits = bits(copies.words(magnitude), negative, machine_type)?;
                    let constant = self.write(|writer| writer.constant(machine_type, bits))?;
                    self.made.push(vec![constant], Some(laid));
                }
            },
            Node::Tuple(fields) => self.made_of_parts((node, fields), Some(0), expect)?,
            Node::Constructed {
                constructor,
                fields,
            } => self.made_of_parts((node, fields), Some(constructor), expect)?,
            Node::Field { value, field } => {
                // A field of a value written where it is taken is that
                // part, the others run for what they do: the value needs
                // no shape of its own.
                if let Node::Tuple(parts) | Node::Constructed { fields: parts, .. } =
                    copies.read(value)
                {
                    let parts = copies.items(parts);
                    self.work.push(Work::Keep {
                        count: parts.len(),
                        kept: field as usize,
                    });
                    for (place, &part) in parts.iter().enumerate().rev() {
                        let expect = match place == field as usize {
                            true => expect,
                            false => Expect::Nothing,
                        };
                        self.work.push(Work::Lower(part, expect, Exit::Push));
                    }
                    return Ok(());
                }
                self.work.push(Work::Select { field });
                self.work.push(Work::Lower(value, Expect::Own, Exit::Push));
            }
            Node::Call {
                callee: Callee::Declared(declared),
                arguments,
            } => {
                let arguments = copies.items(arguments);
                if let Some((bytes, align)) = calls::call(
                    (self.around, &mut *self.laids, &mut self.work),
                    declared,
                    arguments,
                    expect,
                )? {
                    let address = self.write(|writer| writer.address_of_bytes(&bytes, align))?;
                    self.made.push(vec![address], None);
                }
            }
            Node::Call {
                callee: Callee::Copy(callee),
                arguments,
            } => {
                // The block of a held result is chosen first, where it goes.
                let into = self.destination();
                let paused = self.paused()?;
                let mut writer = self.builder.resume(paused);
                let walk = (self.around, &mut *self.laids, &mut self.work);
                let made =
                    calls::call_copy(walk, (callee, copies.items(arguments)), (&mut writer, into));
                self.current = Some(writer.pause());
                made?;
            }
            Node::Items(items) => self.made_of_parts((node, items), None, expect)?,
            Node::Repeated { item, count } => {
                let count = number_of(copies.words(count))?;
                constructions::repeated(self.laids, &mut self.work, (item, count), expect)?;
            }
            Node::FieldAddress {
                address,
                constructor,
                field,
                cell,
            } => {
                let cell = cell.ok_or(waits(Form::FieldAddress))?;
                let (access, at) = memory::field(copies, self.laids, cell, (constructor, field))?;
                let cell = Cell {
                    element: at,
                    size: 0,
                    align: 1,
                    held: Vec::new(),
                };
                self.work.push(Work::Memory {
                    access,
                    cell,
                    arguments: 1,
                    laid: Some(at),
                    symbol: None,
                });
                self.work
                    .push(Work::Lower(address, Expect::Laid(at), Exit::Push));
            }
            Node::Data(data) => {
                let cell = *self
                    .around
                    .cells
                    .get(&data)
                    .ok_or(NotLowered::Fault("a static cell not laid"))?;
                let address = self.write(|writer| writer.data_address(cell))?;
                self.made.push(vec![address], None);
            }
            Node::Code(Callee::Copy(callee)) => {
                let entry = calls::entry(self.around, callee)?;
                let address = self.write(|writer| writer.function_address(entry))?;
                self.made.push(vec![address], None);
            }
            Node::CallValue {
                function,
                arguments,
                prototype,
                result,
            } => {
                let prototype = prototype.ok_or(waits(Form::NoPrototype))?;
                let c_type = self.write(|writer| writer.c_type(copies.prototype(prototype)))?;
                calls::call_value(
                    (self.around, &mut *self.laids, &mut self.work),
                    (function, copies.items(arguments)),
                    (prototype, c_type, result),
                )?;
            }
            Node::Function { .. }
                if let Some(&function) = self.around.functions_written.get(&node) =>
            {
                let address = self.write(|writer| writer.function_address(function))?;
                self.made.push(vec![address], None);
            }
            Node::Code(Callee::Declared(_)) | Node::Function { .. } => {
                return Err(waits(Form::FunctionValue));
            }
            Node::Unwritten => return Err(waits(Form::Unwritten)),
            Node::Bind { .. }
            | Node::Arm { .. }
            | Node::Take { .. }
            | Node::Join { .. }
            | Node::Label { .. }
            | Node::Assume { .. } => {
                return Err(NotLowered::Fault("a statement where a value stands"));
            }
            Node::Sequence { .. } | Node::Match { .. } | Node::Jump { .. } => {}
        }
        Ok(())
    }

    /// A tuple or a value of a constructor, or with no constructor the
    /// items of an array, at the expected shape (`constructions.rs`): a
    /// held one in the block it goes into, or in a slot of its place; a
    /// closed one its bytes in read-only data (`image.rs`).
    fn made_of_parts(
        &mut self,
        (node, parts): (Id<Node>, List),
        constructor: Option<u32>,
        expect: Expect,
    ) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        if let Expect::Laid(laid) = expect
            && let Some(held) = self.laids.held(laid)
            && image::closed(copies, self.laids, (node, laid))
        {
            let bytes = image::image_of(copies, self.laids, (laid, held.size), node)?;
            let align = held.align;
            let address = self.write(|writer| writer.address_of_bytes(&bytes, align))?;
            self.made.push(vec![address], Some(laid));
            return Ok(());
        }
        let parts = copies.items(parts);
        let into = self.destination();
        let paused = self.paused()?;
        let mut writer = self.builder.resume(paused);
        let place = (&mut writer, into);
        let made = match constructor {
            Some(constructor) => constructions::record(
                (self.around, self.laids, &mut self.work),
                (parts, constructor),
                expect,
                place,
            ),
            None => constructions::items((self.laids, &mut self.work), parts, expect, place),
        };
        self.current = Some(writer.pause());
        made
    }

    fn statement(&mut self, node: Id<Node>, expect: Expect, exit: Exit) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        match copies.read(node) {
            Node::Assume { fact, values } => {
                if !facts::written(copies, values, &self.carried) {
                    return Ok(());
                }
                let values = copies.items(values);
                self.work.push(Work::Assume {
                    fact,
                    count: values.len(),
                });
                for &value in values.iter().rev() {
                    self.work.push(Work::Lower(value, Expect::Own, Exit::Push));
                }
            }
            Node::Bind { slot, value } => {
                let expected = match slot {
                    Some(slot) => self.expect_of_slot(slot)?,
                    None => Expect::Nothing,
                };
                self.work.push(Work::Bind(slot));
                self.work.push(Work::Lower(value, expected, Exit::Push));
            }
            Node::Join { function } => {
                let Node::Function {
                    parameters, body, ..
                } = copies.read(function)
                else {
                    return Err(NotLowered::Fault("a join point that is no function"));
                };
                self.targets.insert(
                    node,
                    Target::Join {
                        parameters,
                        body,
                        head: None,
                        turn: None,
                        depth: self.scopes.depth(),
                        turned: Vec::new(),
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
                    height: self.made.height(),
                });
                self.work.push(Work::Lower(entry, expect, exit));
            }
            Node::Take {
                scrutinee,
                constructor,
                fields,
                others,
            } => {
                if let Node::Constructed {
                    constructor: written,
                    ..
                } = copies.read(scrutinee)
                    && written == constructor
                {
                    self.bind_parts(scrutinee, fields)?;
                    return Ok(());
                }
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

    /// The leaves of a variant from the record of its constructor.
    fn construct(&mut self, laid: Id<Laid>, constructor: usize) -> Result<(), NotLowered> {
        let leaves = self.made.take_one()?.leaves;
        self.give(
            Given::Built(Built {
                constructor,
                leaves,
            }),
            Some(laid),
        )
    }

    /// What a row gives at the shape `laid`: made in its block where it
    /// is held.
    fn give(&mut self, made: Given, laid: Option<Id<Laid>>) -> Result<(), NotLowered> {
        if let Some(laid) = laid.filter(|&laid| self.laids.held(laid).is_some()) {
            return self.made_held(laid, |builder, paused, laids, into| {
                held::given(builder, paused, laids, (laid, made), into)
            });
        }
        let leaves = self.split(|writer, laids, _| given_leaves(writer, laids, laid, made))?;
        self.made.push(leaves.map_err(NotLowered::Fault)?, laid);
        Ok(())
    }

    /// The field of a record.
    fn select(&mut self, field: u32) -> Result<(), NotLowered> {
        let made = self.made.take_one()?;
        let laid = made
            .laid
            .ok_or(NotLowered::Fault("a field of a value of no shape"))?;
        if self.laids.held(laid).is_some() {
            let field = self.held_field(&made.leaves, laid, (0, field as usize))?;
            self.made.push_made(field);
            return Ok(());
        }
        let (leaves, part) = self.laids.select(laid, field as usize, &made.leaves)?;
        self.made.push(leaves, part);
        Ok(())
    }

    /// The field `field` of the constructor `constructor` of the held
    /// value at `address` of the shape `laid`: a view or its leaves.
    fn held_field(
        &mut self,
        address: &[Id<Value>],
        laid: Id<Laid>,
        at: (usize, usize),
    ) -> Result<Made, NotLowered> {
        let paused = self.paused()?;
        let (paused, (leaves, laid)) =
            held::field(&mut self.builder, paused, self.laids, (address, laid), at)?;
        self.current = Some(paused);
        Ok(Made { leaves, laid })
    }

    /// The arm a `match` takes where its value is a constructor written
    /// in place, with no tag to read: its fields and its body.
    fn arm_in_place(
        &self,
        scrutinee: Id<Node>,
        arms: List,
    ) -> Result<Option<(List, Id<Node>)>, NotLowered> {
        let copies = self.around.copies;
        let Node::Constructed { constructor, .. } = copies.read(scrutinee) else {
            return Ok(None);
        };
        let written = arms::arms(copies, arms)?;
        let arm = written
            .iter()
            .find(|arm| arm.0 == Some(constructor))
            .or_else(|| written.iter().find(|arm| arm.0.is_none()))
            .ok_or(NotLowered::Fault(
                "a constructor written in place with no arm",
            ))?;
        let body = arm
            .2
            .ok_or(NotLowered::Fault("an arm of a match with no body"))?;
        Ok(Some((arm.1, body)))
    }

    /// Binds each field of a value taken apart where it is written, a
    /// constructor, to the part written for it: its slot, or nothing
    /// where the field is erased, in the order of the parts.
    fn bind_parts(&mut self, value: Id<Node>, fields: List) -> Result<(), NotLowered> {
        let copies = self.around.copies;
        let Node::Constructed { fields: parts, .. } = copies.read(value) else {
            return Err(NotLowered::Fault("parts bound of no constructor"));
        };
        let parts = copies.items(parts);
        let fields = copies.items(fields);
        for (place, &part) in parts.iter().enumerate().rev() {
            let slot = match fields.get(place).map(|&field| copies.read(field)) {
                Some(Node::Local(slot)) => Some(slot),
                _ => None,
            };
            let expect = match slot {
                Some(slot) => self.expect_of_slot(slot)?,
                None => Expect::Nothing,
            };
            self.work.push(Work::Bind(slot));
            self.work.push(Work::Lower(part, expect, Exit::Push));
        }
        Ok(())
    }

    /// A `match`: the arm of each constructor, in place where one arm
    /// takes every constructor, else a switch to a block for each arm.
    fn branch(&mut self, arms: List, expect: Expect, exit: Exit) -> Result<(), NotLowered> {
        // A match of no arm is a path the rules proved nothing reaches: it
        // ends there.
        if self.around.copies.items(arms).is_empty() {
            self.made.take_one()?;
            self.writer()?.unreachable();
            return Ok(());
        }
        let scrutinee = self.scrutinee()?;
        let written = arms::arms(self.around.copies, arms)?;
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
        let scrutinee = self.scrutinee()?;
        let mut written = vec![(Some(constructor), fields, None)];
        written.extend(arms::arms(self.around.copies, others)?);
        self.cases(&scrutinee, written, expect, exit)
    }

    fn scrutinee(&mut self) -> Result<Scrutinee, NotLowered> {
        let made = self.made.take_one()?;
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
        arms: Vec<WrittenArm>,
        expect: Expect,
        exit: Exit,
    ) -> Result<(), NotLowered> {
        let (kind, count) = self.laids.taken_apart(scrutinee.laid)?;
        let arm_of = arm_of(&arms, count);
        let height = self.made.height();
        let work_of = |block, arm: &WrittenArm, exit| Work::Arm {
            block,
            scrutinee: scrutinee.clone(),
            constructor: arm.0,
            fields: arm.1,
            body: arm.2.map(|body| (body, expect, exit)),
            height,
        };
        let mut taken = arm_of.iter().flatten();
        let first = taken.next().copied();
        if let Some(one) = first.filter(|&one| taken.all(|&arm| arm == one)) {
            self.work.push(work_of(None, &arms[one], exit));
            return Ok(());
        }
        let Some(kind) = kind else {
            return Err(NotLowered::Fault("a record taken apart by several arms"));
        };
        // Where the arms go on: the stack's value meets after them.
        let exit = self.merge(expect, exit)?;
        let paused = self.paused()?;
        let mut writer = self.builder.resume(paused);
        // A held variant's tag is read from its block.
        let switched = match self.laids.held(scrutinee.laid) {
            Some(_) => vec![held::tag(
                &mut writer,
                self.laids,
                (scrutinee.leaves[0], scrutinee.laid),
            )?],
            None => scrutinee.leaves.clone(),
        };
        let mut blocks = arms::switch(writer, &switched, kind, &arm_of, arms.len())?;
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
            if let Some(block) = blocks[place].take() {
                self.work.push(work_of(Some(block), &arms[place], exit));
            }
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
            self.scoped(body, expect, exit);
        }
        Ok(())
    }

    /// Lowers `node` as a block of its own, whose cells of the stack end
    /// with it.
    fn scoped(&mut self, node: Id<Node>, expect: Expect, exit: Exit) {
        self.work.push(Work::CloseScope);
        self.work.push(Work::Lower(node, expect, exit));
        self.work.push(Work::OpenScope);
    }

    /// Sets the stack pointer back where the scopes past the first
    /// `depth` began, where any of them made a cell of the stack: before
    /// a jump out of them.
    fn restore_to(&mut self, depth: usize) -> Result<(), NotLowered> {
        if let Some(saved) = self.scopes.saved_past(depth) {
            self.write(|writer| writer.stack_restore(saved))?;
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
        for (place, &node) in copies.items(fields).iter().enumerate() {
            let Node::Local(slot) = copies.read(node) else {
                continue;
            };
            let made = if self.laids.held(scrutinee.laid).is_some() {
                self.held_field(&scrutinee.leaves, scrutinee.laid, (constructor, place))?
            } else {
                let field = self
                    .laids
                    .field(scrutinee.laid, constructor, place)?
                    .ok_or(NotLowered::Fault("a field of no byte bound to a slot"))?;
                let leaves = field
                    .places
                    .iter()
                    .map(|&place| scrutinee.leaves.get(place).copied())
                    .collect::<Option<Vec<_>>>()
                    .ok_or(NotLowered::Fault("a field past the leaves of its value"))?;
                Made {
                    leaves,
                    laid: Some(field.laid),
                }
            };
            if made.laid.is_none() {
                return Err(NotLowered::Fault("a field of no byte bound to a slot"));
            }
            let place = self
                .held
                .get_mut(slot.0 as usize)
                .ok_or(NotLowered::Fault("a slot outside its frame"))?;
            *place = Some(made);
        }
        Ok(())
    }

    /// A jump to a join point, which reserves it the first time.
    fn jump_to_point(&mut self, point: usize, given: &[Id<Value>]) -> Result<(), NotLowered> {
        let depth = self
            .points
            .get(point)
            .ok_or(NotLowered::Fault("a join point not made"))?
            .depth;
        self.restore_to(depth)?;
        if let Some((at, laid)) = self.points.get(point).and_then(|found| found.into) {
            self.split(|writer, laids, _| held::put_in(writer, laids, laid, given, at))??;
        }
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
        let writer = self.writer()?;
        let dominator = writer.block();
        self.current = Some(writer.pause());
        self.points.push(Point {
            dominator,
            depth: self.scopes.depth(),
            parameters,
            reserved: None,
            block: None,
            into: None,
        });
        Ok(self.points.len() - 1)
    }

    /// Where the arms of a construct go on: an exit that pushes the value
    /// becomes a merge after the construct, whose work opens it there;
    /// any other exit stays.
    fn merge(&mut self, expect: Expect, exit: Exit) -> Result<Exit, NotLowered> {
        if exit != Exit::Push {
            return Ok(exit);
        }
        let laid = match expect {
            Expect::Laid(laid) => Some(laid),
            Expect::Own | Expect::Nothing => None,
        };
        // A held value that goes into a block meets there: each arm puts
        // it in, and the point takes nothing.
        let into = laid
            .filter(|&laid| self.laids.held(laid).is_some())
            .and_then(|laid| Some((self.destination()?, laid)));
        let parameters = match into {
            Some(_) => Vec::new(),
            None => expect.leaves(self.laids),
        };
        let point = self.point(parameters)?;
        if let Some(found) = self.points.get_mut(point) {
            found.into = into;
        }
        self.work.push(Work::Open {
            point,
            slots: None,
            laid,
            height: self.made.height(),
        });
        Ok(Exit::Point(point))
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
        let mut given = leaves(self.made.take(count)?);
        if let Some(Target::Join {
            head: Some(_),
            turned,
            ..
        }) = self.targets.get(&target)
            && !turned.is_empty()
        {
            let turned = turned.clone();
            self.write(|writer| held::turn(writer, &turned, &mut given))?;
        }
        match self.targets.get_mut(&target) {
            Some(&mut Target::Join {
                head: Some(_),
                turn: Some(turn),
                depth,
                ..
            }) => {
                self.restore_to(depth)?;
                let writer = self.writer()?;
                writer.jump(turn, &given);
                Ok(())
            }
            Some(&mut Target::Join {
                head: Some(head),
                depth,
                ..
            }) => {
                // The first turn: the one end of every turn, under the
                // head, which goes to the head (`code_form.md`, 3, item 2).
                self.restore_to(depth)?;
                let writer = self.writer()?;
                let types: Vec<MachineType> = given
                    .iter()
                    .map(|&leaf| writer.machine_type(leaf))
                    .collect();
                let paused = writer.pause();
                let reserved = self.builder.reserve_under(head, &types);
                let block = reserved.block();
                if let Some(Target::Join { turn, .. }) = self.targets.get_mut(&target) {
                    *turn = Some(block);
                }
                self.builder.resume(paused).jump(block, &given);
                let writer = self.builder.open(reserved);
                let values: Vec<Id<Value>> = writer.parameters().iter().collect();
                writer.jump(head, &values);
                Ok(())
            }
            Some(Target::Join {
                parameters,
                body,
                head,
                ..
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
                let values: Vec<Id<Value>> = writer.parameters().iter().collect();
                self.current = Some(writer.pause());
                let bound = self.bind_parameters(parameters, &values)?;
                let turned =
                    self.split(|writer, laids, _| held::turned(writer, laids, &values, &bound))??;
                if let Some(Target::Join { turned: place, .. }) = self.targets.get_mut(&target) {
                    *place = turned;
                }
                self.scoped(body, expect, exit);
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
    /// to the values of its block; the shape of each slot bound.
    fn bind_parameters(
        &mut self,
        parameters: List,
        values: &[Id<Value>],
    ) -> Result<Vec<Id<Laid>>, NotLowered> {
        let copies = self.around.copies;
        let mut bound = Vec::new();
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
            bound.extend(laid);
            if let Some(carried) = self.carried.get_mut(slot.0 as usize) {
                *carried = true;
            }
            let place = self
                .held
                .get_mut(slot.0 as usize)
                .ok_or(NotLowered::Fault("a slot outside its frame"))?;
            *place = Some(Made { leaves, laid });
        }
        Ok(bound)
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
        let into = found.into;
        let writer = self.builder.open(reserved);
        let values: Vec<Id<Value>> = match into {
            Some((at, _)) => vec![at],
            None => writer.parameters().iter().collect(),
        };
        self.current = Some(writer.pause());
        match slots {
            Some(slots) => self.bind_parameters(slots, &values).map(|_| ()),
            None => {
                self.made.push(values, laid);
                Ok(())
            }
        }
    }
}
