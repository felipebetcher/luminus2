//! Universe levels (`language/theory.md`, Universes): the facts about
//! levels the rules need, and the levels a block states
//! (`crate::universes`).
//!
//! A comparison of two types (`fits`, `same`) asks, before it answers,
//! that the facts `lower <= upper` it needs hold (`Holds`), named by the
//! term that needs them, so no rule can compare and drop them; so do the
//! fields of a constructor (`FieldsFit`). Each is found among the edges
//! the block states, which a block that mentions this one reads
//! (`World::holds`), with no search. A comparison that read an answer
//! not given yet (`waiting.rs`) asks it and compares again.
//! The block asks at its end that what it states of its levels holds
//! together (`StatedLevels`).
//!
//! A `type` stands at the `max` of the levels of the fields of its
//! constructors, its parameters not counting (`FieldsFit`): each field's
//! level is at most the sort of its `type`.

use luminus_rules::{Feature, Question, Refusal, Value, ValueId, ask, rule};
use luminus_structures::Id;
use luminus_terms::{Declaration, Form, Member, Read};

use crate::World;
use crate::convert::{AtMost, Comparison, Converting};
use crate::evaluate::{Budget, Reader};
use crate::features::Here;
use crate::values::{Environment, Instance, Node, Refinements, Source, Value as Valued};
use crate::waiting::ask_wanted;
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Levels;
impl Feature for Levels {}

/// That the facts hold, as the question of a term needs them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Holds(Id<Asked>, Id<Box<[AtMost]>>);

/// That each field of a constructor of the block is at most the sort of
/// its `type`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldsFit(pub Member);

/// That what the block states of its levels holds together.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StatedLevels;

impl Value for Holds {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()) | u64::from(self.1.word()) << 32)
    }
    fn of(id: ValueId) -> Holds {
        Holds(
            Id::from_word(id.0 as u32).expect("a question"),
            Id::from_word((id.0 >> 32) as u32).expect("a list of facts"),
        )
    }
}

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

impl Question for Holds {
    type Answer = ();
    type Owner = Levels;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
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

/// That the facts `needs`, which the question `asked` needs, hold.
#[rule]
fn require<'b>(asked: Asked, needs: Vec<AtMost>, world: &World<'b>) -> Result<(), Refusal> {
    if needs.is_empty() {
        return Ok(());
    }
    let question = Holds(
        world.asked.intern(asked),
        world.level_facts.intern(needs.into()),
    );
    ask(question).await
}

/// That `found` fits where `expected` is asked, at `context`, and the
/// facts about levels that needs.
#[rule]
pub(crate) fn fits<'b>(
    asked: Asked,
    (context, found, expected): (Context, Valued, Valued),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let needs = compared(asked, (context, found, expected, Comparison::Fits), world).await?;
    require(asked, needs, world).await
}

/// That `found` is `expected`, at `context`, and the facts about levels
/// that needs.
#[rule]
pub(crate) fn same<'b>(
    asked: Asked,
    (context, found, expected): (Context, Valued, Valued),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let needs = compared(asked, (context, found, expected, Comparison::Same), world).await?;
    require(asked, needs, world).await
}

/// The facts about levels the comparison of `found` with `expected` at
/// `context` needs, where it holds. A comparison that failed where it
/// read an answer not given yet asks what it wanted and compares again
/// (`waiting.rs`).
#[rule]
fn compared<'b>(
    asked: Asked,
    (context, found, expected, comparison): (Context, Valued, Valued, Comparison),
    world: &World<'b>,
) -> Result<Vec<AtMost>, Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    loop {
        let (same, wanted, needs) = {
            let mut converting = Converting::new(here.reader_in(context));
            let mut work = budget.work();
            let depth = world.depth(context);
            let same = converting.compare(&mut work, depth, found, expected, comparison);
            (same, work.wanted().to_vec(), converting.needs())
        };
        match same {
            Ok(true) => return Ok(needs),
            Err(Wrong::Bound) => return Err(here.refuse(Wrong::Bound)),
            _ if !wanted.is_empty() => ask_wanted(Some(asked), wanted, world).await?,
            Ok(false) => {
                return Err(here.refuse(Wrong::Mismatch {
                    found: Some(found),
                    expected,
                }));
            }
            Err(wrong) => return Err(here.refuse(wrong)),
        }
    }
}

#[rule]
pub(crate) fn holds<'b>(question: Holds, world: &World<'b>) -> Result<(), Refusal> {
    let asked = world.asked(question.0);
    for fact in world.level_facts.get(question.1).iter() {
        world
            .holds(*fact)
            .map_err(|wrong| world.fault(asked, wrong))?;
    }
    Ok(())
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
            needs.push(AtMost {
                lower: level,
                upper: sort,
            });
        }
        let type_ = here.evaluate(&mut budget, context, binder.type_)?;
        context = world.bind(context, type_, None);
    }
    require(at(type_, Context::EMPTY), needs, world).await
}
