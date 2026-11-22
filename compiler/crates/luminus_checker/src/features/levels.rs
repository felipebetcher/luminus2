//! Universe levels (`language/theory.md`, Universes): the level of each
//! field of a constructor, which the sort of its `type` stands at the
//! `max` of, its parameters not counting (`FieldsFit`). Each is told to
//! the block as what the rules tell of its levels (`table.rs`), as the
//! facts the comparisons need are (`features/conversion.rs`).

use crate::values::Level;
use luminus_rules::InRun;
use luminus_rules::Root;
use luminus_rules::waits;
use luminus_rules::{Feature, Question, Refusal, Value, ValueId, ask, indices, rule};
use luminus_structures::Handle;
use luminus_terms::Term;
use luminus_terms::{Declaration, Form};

use crate::World;
use crate::evaluate::Reader;
use crate::features::block::Declaring;
use crate::features::{Here, computed};
use crate::values::{Environment, Instance, Node, Refinements, Source};
use crate::waiting::Budget;
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Levels;
impl Feature for Levels {}

/// The level of each field of a constructor of the block, told to the
/// `max` the sort of its `type` stands at: the declaration `Declare`
/// checks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldsFit(pub(crate) Handle<Declaring>);

impl Value for FieldsFit {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> FieldsFit {
        FieldsFit(Handle::of(id))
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
    let (member, declaration, source) = *world.declarings.get(question.0);
    let block = world.block;
    let malformed = move || world.member_fault(member, Wrong::Malformed);
    let (Declaration::Constructor { type_, former, .. }, Some(written)) =
        (declaration, block.written(member))
    else {
        return Err(malformed());
    };
    let Some((
        Declaration::Former {
            type_: former_type,
            parameters,
            ..
        },
        former_source,
    )) = crate::member_facts::whole_declaration_of(
        crate::values::Global {
            source: crate::values::Source::Work,
            member: former,
        },
        crate::member_facts::MemberFact::Signature,
        world,
    )
    .await?
    .map_err(|wrong| world.member_fault(member, wrong))?
    else {
        return Err(malformed());
    };
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    let at = move |term, context| Asked {
        term,
        source,
        context,
        expected: None,
        member,
        clock,
        standing: crate::world::Standing::Erased,
        body: None,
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
        root.begin(ending_level(
            reader.in_run(region),
            (former_source, former_type),
        ))
    };
    let (mut budget, sort) =
        computed(at(type_, Context::EMPTY), Budget::new(), step, world).await?;
    let Form::FunctionType { binders, .. } = world.source(source).form(type_) else {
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
            world.tell_levels(world.told_field(part, sort, level)).await;
        }
        context = world.bind(context, type_, None);
    }
    Ok(())
}

/// The level of the sort the declared type `former_type` of a `type`
/// ends in, past its binders.
#[waits]
fn ending_level<'w, 'b>(
    reader: Reader<'w, 'b>,
    (source, former_type): (Source, Term),
) -> Result<Level, Wrong> {
    let store = &reader.world.store;
    let mut sort = reader
        .evaluate(source, Instance::OWN, Environment::EMPTY, former_type)
        .await?;
    let mut depth = 0;
    loop {
        sort = reader.weak_head(sort).await?;
        match store.node(sort) {
            Node::FunctionType { closure, .. } => {
                let count = reader.binders(closure) as u32;
                let variables =
                    reader.freeze_each((depth..depth + count).map(|level| store.variable(level)));
                sort = reader.result(closure, variables).await?;
                depth += count;
            }
            Node::Sort { level, .. } => break Ok(level),
            _ => return Err(Wrong::Malformed),
        }
    }
}
