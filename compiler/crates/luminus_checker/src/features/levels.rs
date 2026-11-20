//! Universe levels (`language/theory.md`, Universes): the facts about
//! levels the rules need, and the levels a block states
//! (`crate::universes`).
//!
//! The facts `lower <= upper` a comparison needs are what it needs of
//! levels (`features/conversion.rs`); so are those of the fields of a
//! constructor (`FieldsFit`), asked the same way. The block asks at its end that what it states of its levels holds
//! together (`StatedLevels`).
//!
//! A `type` stands at the `max` of the levels of the fields of its
//! constructors, its parameters not counting (`FieldsFit`): each field's
//! level is at most the sort of its `type`.

use luminus_rules::{Feature, Question, Refusal, Value, ValueId, ask, rule};
use luminus_terms::{Declaration, Form, Member, Read};

use crate::World;
use crate::convert::{AtMost, Need};
use crate::evaluate::{Budget, Reader};
use crate::features::Here;
use crate::features::conversion::require;
use crate::values::{Environment, Instance, Node, Refinements, Source};
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Levels;
impl Feature for Levels {}

/// That each field of a constructor of the block is at most the sort of
/// its `type`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldsFit(pub Member);

/// That what the block states of its levels holds together.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StatedLevels;

impl Value for FieldsFit {
    fn id(self) -> ValueId {
        ValueId(self.0.index() as u64)
    }
    fn of(id: ValueId) -> FieldsFit {
        FieldsFit(Member::of_index(id.0 as usize))
    }
}

impl Value for StatedLevels {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> StatedLevels {
        StatedLevels
    }
}

impl Question for FieldsFit {
    type Answer = ();
    type Owner = Levels;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl Question for StatedLevels {
    type Answer = ();
    type Owner = Levels;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

#[rule]
pub(crate) fn stated_levels<'b>(_: StatedLevels, world: &World<'b>) -> Result<(), Refusal> {
    crate::universes::check_table(world.block).map_err(|wrong| world.block_fault(None, wrong))
}

#[rule]
pub(crate) fn fields_fit<'b>(question: FieldsFit, world: &World<'b>) -> Result<(), Refusal> {
    let member = question.0;
    let block = world.block;
    let malformed = || world.member_fault(member, Wrong::Malformed);
    let (Some(Declaration::Constructor { type_, former, .. }), Some(written)) =
        (block.declaration(member), block.written(member))
    else {
        return Err(malformed());
    };
    let Some(Declaration::Former {
        type_: former_type,
        parameters,
        ..
    }) = block.declaration(former)
    else {
        return Err(malformed());
    };
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    let at = move |term, context| Asked {
        term,
        context,
        expected: None,
        member,
        clock,
        standing: crate::features::uses::Standing::Erased,
    };
    let mut budget = Budget::new();
    let sort = {
        let reader = Reader {
            world,
            clock,
            refinements: Refinements::NONE,
            context: Context::EMPTY,
            depth: 0,
        };
        let refuse = |wrong| world.fault(at(type_, Context::EMPTY), wrong);
        let store = &world.store;
        let mut sort = reader
            .evaluate(
                &mut budget.work(),
                Source::Work,
                Instance::OWN,
                Environment::EMPTY,
                former_type,
            )
            .map_err(refuse)?;
        let mut depth = 0;
        loop {
            sort = reader.weak_head(&mut budget.work(), sort).map_err(refuse)?;
            match store.node(sort) {
                Node::FunctionType { closure, .. } => {
                    let count = reader.binders(closure) as u32;
                    let variables: Vec<_> = (depth..depth + count)
                        .map(|level| store.variable(level))
                        .collect();
                    sort = reader
                        .result(&mut budget.work(), closure, &variables)
                        .map_err(refuse)?;
                    depth += count;
                }
                Node::Sort { level, .. } => break level,
                _ => return Err(refuse(Wrong::Malformed)),
            }
        }
    };
    let Form::FunctionType { binders, .. } = block.form(type_) else {
        return Ok(());
    };
    let mut context = Context::EMPTY;
    let mut needs = Vec::new();
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let part = at(binder.type_, context);
        let here = Here::new(world, part);
        let typed = ask(world.infer(part)).await?;
        let level = here.sort_level(&mut budget, world.answer(typed).type_)?;
        if index >= parameters as usize {
            needs.push(Need::Level(AtMost {
                lower: level,
                upper: sort,
            }));
        }
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        context = world.bind(context, type_, None);
    }
    require(at(type_, Context::EMPTY), needs, world).await
}
