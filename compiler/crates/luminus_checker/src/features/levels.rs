//! Universe levels (`language/theory.md`, Universes): the facts about
//! levels the rules need, and the levels a block states
//! (`crate::universes`).
//!
//! A rule that needs facts `lower <= upper` (a comparison's, the fields of
//! a constructor's) asks that they hold (`Holds`), named by the term that
//! needs them: each is found among the edges the block states, which a
//! block that mentions this one reads (`World::holds`), with no search.
//! A comparison that failed where it read an answer not given yet
//! (`answers.rs`) is one of what a rule needs: `Holds` asks what it
//! wanted and compares again, until it reads only answers, and then asks
//! that the facts it needs hold.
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
use crate::answers::ask_wanted;
use crate::convert::{AtMost, Comparison, Converting};
use crate::evaluate::{Budget, Reader};
use crate::features::Here;
use crate::values::{Environment, Instance, Node, Refinements, Source};
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Levels;
impl Feature for Levels {}

/// That what the question of a term needs holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Holds(Id<Asked>, Id<Pending>);

/// What a rule needs before it answers: facts about levels, and a
/// comparison to make again once the answers it read are given.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Pending {
    facts: Box<[AtMost]>,
    compared: Option<Compared>,
}

/// A comparison, in `context`, of a value found with one expected.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Compared {
    pub(crate) context: crate::world::Context,
    pub(crate) found: crate::values::Value,
    pub(crate) expected: crate::values::Value,
    pub(crate) comparison: Comparison,
}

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

/// The facts about levels a rule needs, to ask before it answers.
#[must_use = "the facts a rule needs are asked before it answers"]
pub(crate) struct Needed(Option<Holds>);

impl Needed {
    /// The question that the facts hold; none where there are none.
    pub(crate) fn question(self) -> Option<Holds> {
        self.0
    }
}

impl World<'_> {
    /// The facts `needs`, which the question `asked` needs.
    pub(crate) fn needed(&self, asked: Asked, needs: Vec<AtMost>) -> Needed {
        if needs.is_empty() {
            return Needed(None);
        }
        Needed(Some(Holds(
            self.asked.intern(asked),
            self.level_facts.intern(Pending {
                facts: needs.into(),
                compared: None,
            }),
        )))
    }

    /// The comparison `compared`, which the question `asked` needs and
    /// which read answers not given yet: made again once they are.
    pub(crate) fn compared_later(&self, asked: Asked, compared: Compared) -> Needed {
        Needed(Some(Holds(
            self.asked.intern(asked),
            self.level_facts.intern(Pending {
                facts: Box::new([]),
                compared: Some(compared),
            }),
        )))
    }
}

#[rule]
pub(crate) fn holds<'b>(question: Holds, world: &World<'b>) -> Result<(), Refusal> {
    let asked = world.asked(question.0);
    let pending = world.level_facts.get(question.1).clone();
    let mut facts = pending.facts.to_vec();
    if let Some(compared) = pending.compared {
        let here = Here::new(world, asked);
        let mut budget = Budget::new();
        loop {
            let (same, wanted, needs) = {
                let mut converting = Converting::new(here.reader_in(compared.context));
                let mut work = budget.work();
                let same = converting.compare(
                    &mut work,
                    world.depth(compared.context),
                    compared.found,
                    compared.expected,
                    compared.comparison,
                );
                let wanted = work.wanted().to_vec();
                (same, wanted, converting.needs())
            };
            match same {
                Ok(true) => {
                    facts.extend(needs);
                    break;
                }
                _ if !wanted.is_empty() => {}
                Ok(false) => {
                    return Err(here.refuse(Wrong::Mismatch {
                        found: Some(compared.found),
                        expected: compared.expected,
                    }));
                }
                Err(wrong) => return Err(here.refuse(wrong)),
            }
            ask_wanted(Some(asked), wanted, world).await?;
        }
    }
    for fact in &facts {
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
    if let Some(holds) = world.needed(at(type_, Context::EMPTY), needs).question() {
        ask(holds).await?;
    }
    Ok(())
}
