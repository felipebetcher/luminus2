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
//! Here are the walk, its state and the writer every part of it writes
//! through; each node is lowered in `body/nodes.rs`, and a value taken
//! apart in `body/taken.rs`. Each of the two names only this module.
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

mod nodes;
mod taken;

use crate::code::Paused;
use crate::code::function::Value;
use crate::code::{BlockWriter, FunctionBuilder, MachineType};
use crate::lower::held::{self, Own};
use crate::lower::laid::{Laid, Laids};
use crate::lower::not_lowered::NotLowered;
use crate::lower::scopes::Scopes;
use crate::lower::work::{Around, Exit, Expect, Made, Point, Target, Values, Work};
use luminus_copies::{Copy, Node, Slot};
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
}
