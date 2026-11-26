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
//!   (`language/syntax.md`, What is left out), posted where the call is
//!   written (`features/entries.rs`). Once nothing else in its attempt can
//!   move, it reads the slot in the callee's type at the call's arguments
//!   (`luminus_checker::binder_slot`): the trait at the head of the
//!   binder's type there, so a binder whose declared type is a type
//!   parameter takes the trait the call gives it, then the head of the
//!   type the trait is at; it waits on each that is a hole. It applies the instance with each of its binders left out, has
//!   the checker check it
//!   at the binder's type, which fixes the binders the result type
//!   mentions, and requires the binder to be it. Each other binder of the
//!   instance is a premise, a binder left out that takes its own instance
//!   the same way. Where an instance that failed may be the one, the binder
//!   rests on it, unless a way before the table found it.
//! - **A premise whose goal is one before it on the path** is LUS2001
//!   (`repeats_a_goal`): before its instance is applied, its goal is
//!   compared with the goal of each binder an instance up its path was
//!   applied in, the facts about levels aside.
//!
//! An instance the block in work declares is in the table only for the
//! statements after its own, which a cycle reaches: it is not read yet,
//! and a slot at a former of the block in work is counted apart.
//!
//! Time: O(1) expected for a lookup; what `field_held` costs for a field;
//! for an item, one weak head of each head of its slot and the check of
//! one application; for its goal, one comparison for each goal up its
//! path.

use std::sync::Arc;

use luminus_checker::{
    CalleeBinders, Comparison, Global, Holds, Reader, Scope, Solved, Source, Value, Wrong,
    binder_slot, field_held, value_at,
};
use luminus_names::{InstanceAt, Key, Role};
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Hole, Refusal, Stage, Until, ask, known_by,
    region, require, settled, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Form, Target, Term};

use crate::Elaborating;
use crate::features::At;
use crate::features::entries::{applied_to, called};
use crate::features::proofs::decided::mention;
use crate::holes::{Left, Locals, Reading, Stands, entry};

/// The feature of the table of instances.
pub struct Table;
impl luminus_rules::Feature for Table {}

/// `feature` with the rules of the table of instances.
pub(crate) fn listed<'w, 'b: 'w, R: luminus_rules::Rules<'w, Elaborating<'b>>>(
    feature: luminus_rules::Within<'w, Elaborating<'b>, Table, R>,
) -> luminus_rules::Within<'w, Elaborating<'b>, Table, impl luminus_rules::Rules<'w, Elaborating<'b>>>
{
    feature.choose(from_table)
}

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

/// The key of `global` in a slot of the table: of a block the run
/// admitted, by its address; of the block in work, at the address zero,
/// which the names read as the block once it is admitted
/// (`luminus_names::Names::add`).
pub(crate) fn slot_key(world: &Elaborating<'_>, global: Global) -> Key {
    key_of(world, global).unwrap_or((0, global.member))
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
        // An instance that failed keeps its slot, assumed: what reads it
        // rests on that failure and says nothing of its own.
        InstanceAt::RestsOn(..) => Err(at.fault(world, Wrong::RestsOnInstance(trait_, former))),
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

/// Whether `goal`, the goal of `cell`, a binder left out that the table
/// fills, read at `scope`, is one with a goal before it on its path of
/// premises (`language/tokens.md`, The table of instances): the goal of
/// the binder each instance up the path was applied in, as the hole of
/// an application names it (`Left`). Each slot has one instance, and
/// the lookup reads no level, so two goals one but for their levels take
/// the same path: they are compared with the facts about levels aside
/// (`Reader::compare`), as tabled resolution takes two goals that differ
/// in their level metavariables alone as one (Selsam, Ullrich and de
/// Moura, Tabled Typeclass Resolution, 2020; Lean's `MkTableKey`). The
/// comparison waits on each hole it reads until it is told, and runs
/// before the instance is applied: a trial takes all the work of its
/// frame, so a check beside the application would wait under each trial
/// of the premises below it, and the path would grow with no end.
///
/// Time: one comparison for each goal up the path, each stopped at the
/// first head that differs.
#[waits]
fn repeats_a_goal<'w, 'b>(
    (cell, scope, goal): (Hole, Scope, Value),
    world: &'w Elaborating<'b>,
) -> Result<bool, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let depth = checker.scope_depth(scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let mut below = cell;
    loop {
        let Some(within) = applied_in(entry(below, world).await.stands) else {
            return Ok(false);
        };
        // Only an instance the table applied is written in a binder left
        // out: the hole of a call the source writes ends the path.
        let before = entry(within, world).await;
        let (Some(_), Some(type_)) = (applied_in(before.stands), before.type_) else {
            return Ok(false);
        };
        let term = mention(world, type_, depth).map_err(|()| fault(Wrong::Malformed))?;
        let earlier = value_at(checker.asked_at(scope, term), term, checker).await?;
        let one = reader
            .compare(depth, goal, earlier, Comparison::Same)
            .await
            .map_err(fault)?;
        if one {
            return Ok(true);
        }
        below = within;
    }
}

/// The hole of the application a binder left out was left out of, where
/// it is one.
fn applied_in(stands: Stands) -> Option<Hole> {
    match stands {
        Stands::LeftOut {
            left: Left::Binder { within, .. } | Left::Key { within, .. },
            ..
        } => Some(within),
        _ => None,
    }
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
    let index = match holds {
        Holds::Member(member) => return Ok(mention_written(at, member, world)),
        Holds::Field { index } => index,
    };
    let instance = instance_applied((at, acting), instance, world).await?;
    Ok(world.world.growing().projection(instance, index))
}

/// `instance`, written where the node of `at` stands, applied with each of
/// its binders left out: the type it is checked at fixes those its result
/// mentions, and each other is a premise, which takes its own instance.
#[waits]
fn instance_applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    instance: Global,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let mention = mention_written(at, instance, world);
    let callee = called((at, acting), mention, world).await?;
    match callee.type_ {
        Some(_) => applied_to((at, acting), (callee, Array::new()), world).await,
        None => Ok(mention),
    }
}

/// The mention of `global`, a member of a block the run admitted, written
/// where the node of `at` stands.
pub(crate) fn mention_written(at: At<'_>, global: Global, world: &Elaborating<'_>) -> Term {
    let written = world.world.growing();
    match world.world.imported_block(global.source) {
        Some(block) => written.mention(
            Target::Imported(written.import(block, global.member)),
            at.place(),
        ),
        None => written.mention_at(Target::Own(global.member), None),
    }
}

/// That a binder a call leaves out takes the instance the table gives at
/// the slot of its type, where there is one: an action of the fourth
/// stage. It carries the call's node and the names in scope there, the
/// callee's type, and the arguments of the call up to the hole of the
/// binder, its last, interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct FromTable(pub(crate) Handle<TableItem>);

/// What a `FromTable` carries, terms of the store that grows: the call,
/// its statement, node and names in scope, and the arguments up to the
/// hole of the binder, its last.
#[derive(Clone, Debug, luminus_rules::Identity, ContentOrder)]
pub struct TableItem {
    #[store]
    terms: luminus_checker::GrownTerms,
    pub(crate) called: Called,
    pub(crate) at: (u32, luminus_syntax::Node, Locals),
    pub(crate) arguments: Box<[Term]>,
}

/// The call a binder is left out of: its scope and its callee's type.
pub(crate) type Called = (Scope, CalleeBinders);

impl Action for FromTable {
    type Owner = Table;
}

impl<'b> Choice<Elaborating<'b>> for FromTable {
    const STAGE: Stage = TABLE;
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        world.term_hole(*world.table_items.get(self.0).arguments.last()?)
    }
}

impl Elaborating<'_> {
    /// That the last of `arguments`, a hole for a binder of `callee` the
    /// call of the node of `at` leaves out, takes its instance.
    pub(crate) fn table_item(
        &self,
        at: At<'_>,
        callee: CalleeBinders,
        arguments: &[Term],
    ) -> FromTable {
        let place = (at.index, at.node, at.locals);
        FromTable(self.table_items.intern(TableItem {
            terms: luminus_checker::GrownTerms,
            called: (at.scope, callee),
            at: place,
            arguments: arguments.into(),
        }))
    }
}

/// The instance at the slot of the type of the binder of `action`, read in
/// the callee's type at the arguments before it, applied with each of its
/// binders left out, checked at that type and required to be the binder;
/// nothing where the type is at no slot the table fills.
#[waits]
pub(crate) fn from_table<'w, 'b>(
    action: FromTable,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let TableItem {
        called: (scope, callee),
        at: (statement, call, locals),
        arguments,
        ..
    } = world.table_items.get(action.0);
    let (scope, callee, statement, call, locals) = (*scope, *callee, *statement, *call, *locals);
    let (&hole, before) = arguments
        .split_last()
        .expect("an item's arguments end with its hole");
    let mut values = Array::new();
    for &argument in before {
        let value = value_at(checker.asked_at(scope, argument), argument, checker).await?;
        values = values.with(value, world);
    }
    let asked = checker.asked_at(scope, hole);
    let Some((trait_, former, type_)) = binder_slot(asked, (callee, values), checker).await? else {
        return Ok(());
    };
    let Form::Unknown { unknown: cell, .. } = checker.growing().form(hole) else {
        return Err(checker.member_fault(checker.scope_member(scope), Wrong::Malformed));
    };
    let at = At {
        hole: cell,
        statement: world.syntax.statements[statement as usize],
        index: statement,
        node: call,
        reading: Reading::Value,
        locals,
        scope,
        type_: None,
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
        // An instance that failed keeps its slot, assumed, unless a way
        // before the table found the binder: nothing then rests on it.
        // What reads it rests on that failure and says nothing of its own.
        InstanceAt::RestsOn(..) => {
            let read = settled::<Solved>(acting, cell);
            if known_by(acting, Until::choice(action), read)
                .await
                .is_some()
            {
                return Ok(());
            }
            return Err(at.fault(world, Wrong::RestsOnInstance(trait_, former)));
        }
        InstanceAt::Absent => return Ok(()),
    };
    if repeats_a_goal((cell, scope, type_), world).await? {
        return Err(at.fault(world, Wrong::GoalRepeated));
    }
    let term = instance_applied((at, acting), instance, world).await?;
    let checked = checker.asked_at(scope, term).expecting(Some(type_));
    ask(checker.check(checked)).await?;
    let value = value_at(asked, hole, checker).await?;
    let instance = value_at(checker.asked_at(scope, term), term, checker).await?;
    let same = (asked.context(), value, instance, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
    Ok(())
}
