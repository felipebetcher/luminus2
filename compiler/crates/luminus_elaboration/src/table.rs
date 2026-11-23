//! The table of instances (`language/tokens.md`, The table of instances),
//! as the core reads it.
//!
//! - **A slot** is a trait and the former at the head of the type it is
//!   at. Each slot has one instance (the orphan rule), so finding it is one
//!   lookup, with no search: `Names::instance_at`, which the elaborator of
//!   today reads too, over the blocks before the one in work.
//! - **What a field of an instance holds** is the member an operator is
//!   written as at that former (`luminus_checker::field_held`): the
//!   elaborator writes it, and the checker checks the call it is in as any
//!   call, with no search.
//!
//! - **A binder a call leaves out** whose type is at a slot the table
//!   fills takes that instance (`FromTable`), an item of the fourth stage
//!   (`language/syntax.md`, What is left out): once nothing else in its
//!   attempt can move, it waits on the heads of its slot, applies the
//!   instance with each of its binders left out, has the checker check it
//!   at the binder's type, which fixes the binders the result type
//!   mentions, and requires the binder to be it. Each other binder of the
//!   instance is a premise, a binder left out that takes its own instance
//!   the same way.
//!
//! An instance the block in work declares is in the table only for the
//! statements after its own, which a cycle reaches: it is not read yet,
//! and a slot at a former of the block in work is counted apart.
//!
//! Time: O(1) expected for a lookup; what `field_held` costs for a field;
//! for an item, one weak head of each head of its slot and the check of
//! one application.

use std::sync::Arc;

use luminus_checker::{Comparison, Global, Holds, Source, Wrong, field_held, slot_at, value_at};
use luminus_elaborator::{InstanceAt, Key, Role};
use luminus_rules::{
    Acting, Action, Array, Cell, Refusal, Stage, Value, ValueId, ask, indices, require, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Target, Term};

use crate::Elaborating;
use crate::forms::entries::{applied_to, called};
use crate::forms::mentions::written_at;
use crate::forms::{At, left_out};
use crate::holes::{Locals, Reading, entry};

/// The stage of the table of instances: the fourth of the language's ways
/// of finding a binder a call leaves out (`language/syntax.md`, What is
/// left out), after tokens, a type's one value and decided holes.
pub(crate) const TABLE: Stage = Stage(4);

/// The key the table names a member of a block the run admitted by; none
/// for a member of the block in work.
fn key_of(world: &Elaborating<'_>, global: Global) -> Option<Key> {
    match global.source {
        Source::Imported(_) => world
            .world
            .imported_block(global.source)
            .map(|block| (Arc::as_ptr(block) as usize, global.member)),
        Source::Work | Source::Written => None,
    }
}

/// The key of the member that plays `role` for the file.
fn role_key(world: &Elaborating<'_>, role: Role) -> Option<Key> {
    let (block, member) = world.syntax.names.role_played(world.syntax.program, role)?;
    Some((Arc::as_ptr(block) as usize, member))
}

/// The instance the table gives at the slot of the trait that plays
/// `trait_` and `former`, read for the node of `at`; none where it gives
/// none. A slot the core does not read yet is counted apart at the node.
pub(crate) fn instance_at(
    at: At<'_>,
    (trait_, former): (Role, Global),
    world: &Elaborating<'_>,
) -> Result<Option<Global>, Refusal> {
    let Some(trait_) = role_key(world, trait_) else {
        return Err(at.fault(
            world,
            Wrong::Unwritten("an operator whose trait is not played"),
        ));
    };
    let Some(former) = key_of(world, former) else {
        return Err(at.fault(world, Wrong::Unwritten("an instance of the block in work")));
    };
    match world
        .syntax
        .names
        .instance_at(world.syntax.program, (trait_, former))
    {
        InstanceAt::Declared(block, member) => Ok(Some(world.world.imported_global(block, member))),
        InstanceAt::RestsOn(..) => {
            Err(at.fault(world, Wrong::Unwritten("an instance whose type failed")))
        }
        InstanceAt::Absent => Ok(None),
    }
}

/// What the field `field` of `instance` holds, read where the node of `at`
/// stands.
#[waits]
pub(crate) fn holds<'w, 'b>(
    at: At<'b>,
    (instance, field): (Global, &'static str),
    world: &'w Elaborating<'b>,
) -> Result<Holds, Refusal> {
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, checker.growing().sort_at(None, None));
    field_held(asked, (instance, field), checker)
        .await?
        .ok_or_else(|| at.fault(world, Wrong::Malformed))
}

/// What an operation of `instance` is written as for the node of `at`:
/// the member its field holds, or the field itself, of the instance with
/// each of its binders left out.
#[waits]
pub(crate) fn held_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (instance, holds): (Global, Holds),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let (binders, index) = match holds {
        Holds::Member(member) => return Ok(mention_written(at, member, world)),
        Holds::Field { binders, index } => (binders, index),
    };
    let written = world.world.growing();
    let mut term = mention_written(at, instance, world);
    if binders > 0 {
        let mut arguments: Array<Term> = Array::new();
        for binder in indices(0..binders as usize) {
            let hole = left_out(
                (at, acting),
                (at.node, binder as u32),
                (at.scope, at.locals),
                world,
            )
            .await?;
            arguments = arguments.with(hole, world);
        }
        term = written.application(term, arguments.read(world));
    }
    Ok(written.projection(term, index))
}

/// The mention of `global`, a member of a block the run admitted, written
/// where the node of `at` stands.
pub(crate) fn mention_written(at: At<'_>, global: Global, world: &Elaborating<'_>) -> Term {
    let written = world.world.growing();
    match world.world.imported_block(global.source) {
        Some(block) => written.mention(
            Target::Imported(written.import(block, global.member)),
            written_at(at),
        ),
        None => written.mention_at(Target::Own(global.member), None),
    }
}

/// That a binder a call leaves out takes the instance the table gives at
/// the slot of its type, where there is one: an action of the fourth
/// stage. It carries the binder's hole, the statement and the node of the
/// call, and the names in scope there, interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FromTable(Handle<(Cell, u32, luminus_syntax::Node, Locals)>);

impl Value for FromTable {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> FromTable {
        FromTable(Handle::of(id))
    }
}

impl Action for FromTable {
    type Owner = crate::forms::Forms;
    fn stage(self) -> Stage {
        TABLE
    }
}

impl Elaborating<'_> {
    /// That `hole`, a binder the call `call` of the statement `statement`
    /// leaves out with the names `locals` in scope, takes its instance.
    pub(crate) fn table_item(
        &self,
        hole: Cell,
        (statement, call): (u32, luminus_syntax::Node),
        locals: Locals,
    ) -> FromTable {
        FromTable(self.table_items.intern((hole, statement, call, locals)))
    }
}

/// The instance at the slot of the type of the binder of `action`, applied
/// with each of its binders left out, checked at that type and required to
/// be the binder; nothing where the type is at no slot the table fills.
#[waits]
pub(crate) fn from_table<'w, 'b>(
    action: FromTable,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let (hole, statement, call, locals) = *world.table_items.get(action.0);
    let checker = &world.world;
    let Some(described) = entry(hole, world).await else {
        return Ok(());
    };
    let Some(type_hole) = described.type_ else {
        return Ok(());
    };
    let at = At {
        hole,
        statement: world.syntax.statements[statement as usize],
        index: statement,
        node: call,
        reading: Reading::Value,
        locals,
        scope: described.scope,
        type_: Some(type_hole),
    };
    let type_mention = at.mention(world, type_hole)?;
    let asked = checker.asked_at(at.scope, type_mention);
    let type_ = value_at(asked, type_mention, checker).await?;
    let Some((trait_, former)) = slot_at(asked, type_, checker).await? else {
        return Ok(());
    };
    let (Some(trait_), Some(former)) = (key_of(world, trait_), key_of(world, former)) else {
        return Err(at.fault(world, Wrong::Unwritten("an instance of the block in work")));
    };
    let instance = match world
        .syntax
        .names
        .instance_at(world.syntax.program, (trait_, former))
    {
        InstanceAt::Declared(block, member) => world.world.imported_global(block, member),
        InstanceAt::RestsOn(..) => {
            return Err(at.fault(world, Wrong::Unwritten("an instance whose type failed")));
        }
        InstanceAt::Absent => return Ok(()),
    };
    // Each binder of the instance left out: the result type fixes those it
    // mentions, and each other is a premise.
    let mention = mention_written(at, instance, world);
    let callee = called(at, mention, world).await?;
    let term = match callee.type_ {
        Some(_) => applied_to((at, acting), (callee, Array::new()), world).await?,
        None => mention,
    };
    let checked = checker.asked_at(at.scope, term).expecting(Some(type_));
    ask(checker.check(checked)).await?;
    let hole_mention = at.mention(world, hole)?;
    let asked = checker.asked_at(at.scope, hole_mention);
    let value = value_at(asked, hole_mention, checker).await?;
    let instance = value_at(checker.asked_at(at.scope, term), term, checker).await?;
    let same = (asked.context(), value, instance, Comparison::Same);
    require(checker.converts(asked, same), &[], ()).await;
    Ok(())
}
