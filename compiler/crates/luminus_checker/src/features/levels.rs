//! Universe levels (`language/theory.md`, Universes): the level of each
//! field of a constructor, which the sort of its `type` stands at the
//! `max` of, its parameters not counting (`FieldsFit`). Each is told to
//! the block as what the rules tell of its levels (`table.rs`), as the
//! facts the comparisons need are (`features/conversion.rs`).

use crate::values::Level;
use luminus_rules::Root;
use luminus_rules::Values;
use luminus_rules::waits;
use luminus_rules::{Feature, Question, Refusal, Value, ValueId, ask, indices, rule, tells};
use luminus_terms::Term;
use luminus_terms::{Declaration, Form, Member, Read};

use crate::World;
use crate::evaluate::Reader;
use crate::features::block::AdmitBlock;
use crate::features::{Here, computed};
use crate::table::LevelsTold;
use crate::values::{Environment, Instance, Node, Refinements, Source};
use crate::waiting::Budget;
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Levels;
impl Feature for Levels {}

/// The level of each field of a constructor of the block, told to the
/// `max` the sort of its `type` stands at.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldsFit(pub Member);

impl Value for FieldsFit {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> FieldsFit {
        FieldsFit(Member::of_index(u64::of(id) as usize))
    }
}

impl Question for FieldsFit {
    type Answer = ();
    type Owner = Levels;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

#[rule]
pub(crate) fn fields_fit<'w, 'b>(question: FieldsFit, world: &'w World<'b>) -> Result<(), Refusal> {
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
        standing: crate::world::Standing::Erased,
    };
    let reader = Reader {
        world,
        region: (),
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(ending_level(reader.in_run(region), former_type))
    };
    let (mut budget, sort) =
        computed(at(type_, Context::EMPTY), Budget::new(), step, world).await?;
    let Form::FunctionType { binders, .. } = block.form(type_) else {
        return Ok(());
    };
    let mut context = Context::EMPTY;
    for index in indices(0..binders.len()) {
        let binder = binders.get(index);
        let part = at(binder.type_, context);
        let here = Here::new(world, part);
        let typed = ask(world.infer(part)).await?;
        let typed_type = world.answer(typed).type_;
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(
                here.in_run(region)
                    .type_written(typed_type, (context, binder.type_)),
            )
        };
        let (level, type_);
        (budget, (level, type_)) = computed(part, budget, step, world).await?;
        if index >= parameters as usize {
            tells::<LevelsTold>()
                .tell(AdmitBlock, LevelsTold, world.told_field(part, sort, level))
                .await;
        }
        context = world.bind(context, type_, None);
    }
    Ok(())
}

/// The level of the sort the declared type `former_type` of a `type`
/// ends in, past its binders.
#[waits]
fn ending_level<'w, 'b>(reader: Reader<'w, 'b>, former_type: Term) -> Result<Level, Wrong> {
    let store = &reader.world.store;
    let mut sort = reader
        .evaluate(Source::Work, Instance::OWN, Environment::EMPTY, former_type)
        .await?;
    let mut depth = 0;
    loop {
        sort = reader.weak_head(sort).await?;
        match store.node(sort) {
            Node::FunctionType { closure, .. } => {
                let count = reader.binders(closure) as u32;
                let variables = Values::new(run);
                for level in depth..depth + count {
                    variables.push(run, store.variable(level));
                }
                sort = reader
                    .result_values(closure, Values::of(run, variables.read(&run)))
                    .await?;
                depth += count;
            }
            Node::Sort { level, .. } => break Ok(level),
            _ => return Err(Wrong::Malformed),
        }
    }
}
