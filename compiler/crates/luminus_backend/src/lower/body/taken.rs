//! A value taken apart: by a `match` or a statement that takes a case,
//! the arm of each constructor and the fields it binds, from the tag, the
//! leaf of the niche, or the parts of a constructor written in place
//! (`body.rs`, A match).
//!
//! Time: O(the arms and the fields bound). Space: a block for each arm
//! taken.

use super::Walk;
use crate::lower::arms::{self, WrittenArm, arm_of};
use crate::lower::held;
use crate::lower::not_lowered::NotLowered;
use crate::lower::work::{Exit, Expect, Made, Scrutinee, Work};
use luminus_copies::{List, Node};
use luminus_structures::Id;

impl Walk<'_, '_> {
    /// The arm a `match` takes where its value is a constructor written
    /// in place, with no tag to read: its fields and its body.
    pub(super) fn arm_in_place(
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
    pub(super) fn bind_parts(&mut self, value: Id<Node>, fields: List) -> Result<(), NotLowered> {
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
    pub(super) fn branch(
        &mut self,
        arms: List,
        expect: Expect,
        exit: Exit,
    ) -> Result<(), NotLowered> {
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
    pub(super) fn take_apart(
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

    pub(super) fn scrutinee(&mut self) -> Result<Scrutinee, NotLowered> {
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
    pub(super) fn cases(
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
    pub(super) fn arm(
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
    pub(super) fn scoped(&mut self, node: Id<Node>, expect: Expect, exit: Exit) {
        self.work.push(Work::CloseScope);
        self.work.push(Work::Lower(node, expect, exit));
        self.work.push(Work::OpenScope);
    }

    /// Sets the stack pointer back where the scopes past the first
    /// `depth` began, where any of them made a cell of the stack: before
    /// a jump out of them.
    pub(super) fn restore_to(&mut self, depth: usize) -> Result<(), NotLowered> {
        if let Some(saved) = self.scopes.saved_past(depth) {
            self.write(|writer| writer.stack_restore(saved))?;
        }
        Ok(())
    }

    /// Binds each field of a constructor to its slot, from the leaves of
    /// the value that holds it.
    pub(super) fn bind_fields(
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
}
