//! What a declaration states that its class must bear out
//! (`language/syntax.md`, Definitions, Declared values;
//! `language/theory.md`, Conversion and equality).
//!
//! - A member the block states gives a proof has a type that is a
//!   proposition, or a function type to one.
//! - A declared type or former writes its class in the place of `Type`: a
//!   bare `Type` at the end of the type of an `external` is refused.
//! - A declared value, or a definition that is no function and no type,
//!   holds nothing used once, which nothing would give; and a declared
//!   value in the program is an address the linker gives, so of any other
//!   `free` type each mention would be a hidden load. A mark before the
//!   type of a declared value fits it as on a binder.
//! - Only tracked functions pass on the token of an invariant open
//!   (`language/concurrency.md`, Invariants): a function type that runs,
//!   declared, holds an `Opened` in no binder that is no key and holds its
//!   value in the program, nor in its result.
//!
//! Time: the class of the type, past the read of its binders.

use luminus_rules::InRun;
use luminus_rules::Root;
use luminus_rules::waits;
use luminus_rules::{Array, Question, Refusal, ValueId, ask, indices, require, rule};
use luminus_structures::Handle;
use luminus_terms::{Class, Declaration, Form, Kind, Known, Table};

use super::class::{Answer, TypeClass};
use super::{Fit, Properties, Property, Sought};
use crate::World;
use crate::evaluate::Reader;
use crate::features::block::Declaring;
use crate::values::{Closure, Environment, Instance, Node, Refinements, Value};
use crate::waiting::{Budget, driven};
use crate::world::{Asked, Clock, Context, Wrong};

/// What the class of a member's declared type must bear out: the
/// declaration `Declare` checks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Stated(pub(crate) Handle<Declaring>);

impl luminus_rules::Value for Stated {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Stated {
        Stated(Handle::of(id))
    }
}

impl Question for Stated {
    type Answer = ();
    type Owner = Properties;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

#[rule]
pub(crate) fn stated<'w, 'b>(question: Stated, world: &'w World<'b>) -> Result<(), Refusal> {
    let (member, declaration, source) = *world.declarings.get(question.0);
    let block = world.block;
    let Some(written) = block.written(member) else {
        return Err(world.member_fault(member, Wrong::Malformed));
    };
    let at = Asked {
        term: declaration.type_(),
        source,
        context: Context::EMPTY,
        expected: None,
        member,
        clock: Clock {
            declared: member.index() as u32,
            position: written.declared,
        },
        standing: crate::world::Standing::Erased,
        body: None,
    };
    let refuse = move |wrong| world.fault(at, wrong);
    let reader = Reader {
        world,
        region: (),
        clock: at.clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(reader.in_run(region).evaluate(
            source,
            Instance::OWN,
            Environment::EMPTY,
            at.term,
        ))
    };
    let (budget, type_) = driven(Some(at), Budget::new(), step, world).await?;
    let type_ = type_.map_err(refuse)?;
    let clock = world.whole_clock();
    if block.gives_proof(member) {
        let class = ask(world.property(Property::Class, type_, Context::EMPTY, clock))
            .await
            .map_err(|refusal| world.placed(at, refusal))?;
        if !TypeClass::of_word(class.0).proposition {
            return Err(refuse(Wrong::ProofNotShown));
        }
    }
    let (external, mark) = match declaration {
        Declaration::External { mark, .. } => (true, mark),
        Declaration::Definition { .. } => (false, None),
        _ => return Ok(()),
    };
    if let Some(mark) = mark {
        require(
            world.fits(at, type_, Context::EMPTY, Fit::Mark(mark)),
            &[],
            (),
        )
        .await;
    }
    // The sort or the value its type ends in, past the binders of a
    // function type.
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(ends_in(reader.in_run(region), type_))
    };
    let (_, read) = driven(Some(at), budget, step, world).await?;
    let (head, result) = read.map_err(refuse)?;
    if let Node::FunctionType {
        kind: Kind::Runs,
        closure,
    } = world.store.node(head)
    {
        passes_no_opened(at, closure, world).await?;
    }
    if let Node::Sort { class, .. } = world.store.node(result) {
        return if class.is_none() && external {
            Err(refuse(Wrong::BareType))
        } else {
            Ok(())
        };
    }
    if result != head {
        return Ok(());
    }
    let class = ask(world.property(Property::Class, type_, Context::EMPTY, clock))
        .await
        .map_err(|refusal| world.placed(at, refusal))?;
    let class = TypeClass::of_word(class.0);
    let nothing_gives = match mark {
        Some(Class::Ghost | Class::Free) => false,
        Some(Class::Linear) => true,
        Some(Class::Tracked | Class::Proposition) | None => class.used_once != Answer::No,
    };
    let in_program = !matches!(mark, Some(Class::Ghost | Class::Tracked))
        && class.in_program == Answer::Yes
        && class.used_once == Answer::No;
    let address = reader.applied(head).is_some_and(|(global, ..)| {
        matches!(
            reader.known(global),
            Some(Known::Former {
                table: Some(Table::Address),
                ..
            })
        )
    });
    if nothing_gives || (external && in_program && !address) {
        return Err(refuse(Wrong::NothingGives));
    }
    Ok(())
}

/// Refuses a function type that runs, of `closure`, one of whose binders
/// that is no key, held in the program, or whose result, holds an
/// `Opened`.
#[rule]
fn passes_no_opened<'w, 'b>(
    at: Asked,
    closure: Closure,
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let refuse = move |wrong| world.fault(at, wrong);
    let reader = Reader {
        world,
        region: (),
        clock: at.clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let clock = world.whole_clock();
    let mut budget = Budget::new();
    let binders = match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } => binders,
        _ => return Err(refuse(Wrong::Malformed)),
    };
    let mut context = Context::EMPTY;
    let mut variables = Array::new();
    for index in indices(0..binders.len()) {
        let reader = Reader {
            context,
            depth: index as u32,
            ..reader
        };
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(
                reader
                    .in_run(region)
                    .binder_type(closure, variables.read(world)),
            )
        };
        let type_;
        (budget, type_) = driven(Some(at), budget, step, world).await?;
        let type_ = type_.map_err(refuse)?;
        let binder = binders.get(index);
        if !binder.constant && binder.mark != Some(Class::Ghost) {
            // A binder held `tracked` reads the class a `type` states of
            // its fields.
            let class = match binder.mark {
                Some(Class::Tracked) => Property::Fields,
                _ => Property::Class,
            };
            let class = ask(world.property(class, type_, context, clock))
                .await
                .map_err(|refusal| world.placed(at, refusal))?;
            let class = TypeClass::of_word(class.0);
            let ghost = class.in_program == Answer::No && class.used_once == Answer::No;
            if !ghost && holds_opened(at, (type_, context), world).await? {
                return Err(refuse(Wrong::OpenedPassed));
            }
        }
        context = world.bind(context, type_, None);
        variables = variables.with(world.store.variable(index as u32), world);
    }
    let reader = Reader {
        context,
        depth: binders.len() as u32,
        ..reader
    };
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(reader.in_run(region).result(closure, variables.read(world)))
    };
    let (_, result) = driven(Some(at), budget, step, world).await?;
    let result = result.map_err(refuse)?;
    if holds_opened(at, (result, context), world).await? {
        return Err(refuse(Wrong::OpenedPassed));
    }
    Ok(())
}

/// Whether a value of `type_`, read in `context`, holds an `Opened`.
#[rule]
fn holds_opened<'w, 'b>(
    at: Asked,
    (type_, context): (Value, Context),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let property = Property::Holds(Sought::Opened);
    let holds = ask(world.property(property, type_, context, world.whole_clock()))
        .await
        .map_err(|refusal| world.placed(at, refusal))?;
    Ok(holds.0 != 0)
}

/// `type_` at its weak head, and the sort or the value it ends in, past
/// the binders of a function type.
#[waits]
fn ends_in<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<(Value, Value), Wrong> {
    let world = reader.world;
    let head = reader.weak_head(type_).await?;
    let mut result = head;
    if let Node::FunctionType { closure, .. } = world.store.node(head) {
        let count = reader.binders(closure) as u32;
        let variables = reader.freeze_each((0..count).map(|level| world.store.variable(level)));
        let under = reader.result(closure, variables).await?;
        result = reader.weak_head(under).await?;
    }
    Ok((head, result))
}
