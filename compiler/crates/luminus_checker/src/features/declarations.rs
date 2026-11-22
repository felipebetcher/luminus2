//! What a declaration asks of its type, past being a type.
//!
//! - A former (`language/syntax.md`, Inductive types): its type is its
//!   binders, then a sort; the first `parameters` binders are its
//!   parameters, the rest its indices.
//! - A constructor (Inductive types, Parameters and indices): its type is
//!   the parameters of its former, of the same types, then its fields;
//!   its result is the former at those parameters, as variables, the same
//!   variables in every constructor's result as written, and at an index
//!   for each binder of the former past them.
//! - An `external` (`language/syntax.md`, Attributes, Declarations): `...`
//!   stands among the binders of a function type that runs; `polarity` and
//!   `depth` stand before one that gives a sort, `polarity` naming binders
//!   of a sort and `depth` a binder. That the binder of `depth` is of the
//!   `Natural` or of the `Bound` of a `Mask` is read by the feature of
//!   judgments, whose rule reads it.
//!
//! Time: an evaluation of each binder's type and a comparison of each
//! parameter's; space: one variable for each binder.

use luminus_rules::Root;
use luminus_rules::{
    Array, Feature, Question, Refusal, Value as RuleValue, ValueId, indices, require_that, rule,
};
use luminus_rules::{InRun, waits};
use luminus_structures::Handle;
use luminus_terms::{Declaration, Kind, Polarities, Polarity, Term};

use crate::World;
use crate::evaluate::Reader;
use crate::features::block::Declaring;
use crate::features::stepped;
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, Refinements, Source, Value,
};
use crate::waiting::{Budget, driven};
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Declarations;
impl Feature for Declarations {}

/// That a member's type has the shape its declaration asks: the
/// declaration `Declare` checks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Shape(pub(crate) Handle<Declaring>);

impl RuleValue for Shape {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Shape {
        Shape(Handle::of(id))
    }
}

impl Question for Shape {
    type Answer = ();
    type Owner = Declarations;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// A type read as its binders and its result: the closure of its
/// function type and its kind, where it is one, and how many binders it
/// has.
#[derive(Clone, Copy, Debug)]
struct Telescope {
    closure: Option<(Kind, Closure)>,
    binders: usize,
    whole: Value,
}

impl Telescope {
    #[waits]
    fn of<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<Telescope, Wrong> {
        let whole = reader.weak_head(type_).await?;
        Ok(match reader.store().node(whole) {
            Node::FunctionType { kind, closure } => Telescope {
                closure: Some((kind, closure)),
                binders: reader.binders(closure),
                whole,
            },
            _ => Telescope {
                closure: None,
                binders: 0,
                whole,
            },
        })
    }

    /// The type of binder `before.len()`, the binders before it given.
    #[waits]
    fn binder<'w, 'b>(self, reader: Reader<'w, 'b>, before: &'w [Value]) -> Result<Value, Wrong> {
        let (_, closure) = self.closure.ok_or(Wrong::Malformed)?;
        reader.binder_type(closure, before).await
    }

    /// The result, every binder given.
    #[waits]
    fn result<'w, 'b>(self, reader: Reader<'w, 'b>, binders: &'w [Value]) -> Result<Value, Wrong> {
        match self.closure {
            Some((_, closure)) => reader.result(closure, binders).await,
            None => Ok(self.whole),
        }
    }
}

#[rule]
pub(crate) fn shape<'w, 'b>(question: Shape, world: &'w World<'b>) -> Result<(), Refusal> {
    let (member, declaration, source) = *world.declarings.get(question.0);
    let block = world.block;
    let malformed = move || world.member_fault(member, Wrong::Malformed);
    let written = block.written(member).ok_or_else(malformed)?;
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    // A declared type is read where nothing runs.
    let at = move |context| Asked {
        term: declaration.type_(),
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
    let fault = at(Context::EMPTY);
    let refuse = move |wrong| world.fault(fault, wrong);
    match declaration {
        Declaration::Former {
            type_, parameters, ..
        } => {
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(former_shape(
                    reader.in_run(region),
                    fault,
                    type_,
                    parameters,
                ))
            };
            stepped(fault, Budget::new(), step, world).await?;
            Ok(())
        }
        Declaration::Constructor { type_, former, .. } => {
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
            .map_err(refuse)?
            else {
                return Err(malformed());
            };
            let parameters = parameters as usize;
            // The binders of the parameters, of the former and of the
            // constructor, each in the context of those before it.
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(constructor_parameters(
                    reader.in_run(region),
                    fault,
                    ((former_source, former_type), type_),
                    parameters,
                ))
            };
            let (budget, of_former, own, variables, pairs) = {
                let (budget, (of_former, own, variables, pairs)) =
                    stepped(fault, Budget::new(), step, world).await?;
                let (variables, pairs) = (Array::of(variables, world), Array::of(pairs, world));
                (budget, of_former, own, variables, pairs)
            };
            // Of the same type, at the same levels: each fits where the
            // other is asked.
            for pair in indices(0..pairs.len()) {
                let (context, found, expected) = pairs.read(world)[pair];
                for side in indices(0..2) {
                    let (found, expected) = [(found, expected), (expected, found)][side];
                    require_that(world.fits_where(at(context), (context, found, expected))).await;
                }
            }
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(constructor_result(reader.in_run(region), own, variables))
            };
            let (_, result) = driven(Some(fault), budget, step, world).await?;
            let result = result.map_err(refuse)?;
            let own_former = Global {
                source: Source::Work,
                member: former,
            };
            let is_former_at = applied(world, result).is_some_and(|(global, arguments)| {
                global == own_former
                    && arguments.len() == of_former.binders
                    && arguments[..parameters] == variables.read(world)[..parameters]
            });
            if is_former_at {
                Ok(())
            } else {
                Err(refuse(Wrong::ConstructorResult))
            }
        }
        Declaration::External {
            type_,
            variadic,
            polarities,
            depth,
            ..
        } => {
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(external_shape(
                    reader.in_run(region),
                    fault,
                    type_,
                    (variadic, polarities, depth),
                ))
            };
            stepped(fault, Budget::new(), step, world).await?;
            Ok(())
        }
        Declaration::Declared { .. } | Declaration::Definition { .. } => Ok(()),
    }
}

/// The telescope of the declared type `term`, read where `fault` stands.
#[waits]
fn telescope_of<'w, 'b>(
    reader: Reader<'w, 'b>,
    fault: Asked,
    (source, term): (Source, Term),
) -> Result<Telescope, Refusal> {
    let refuse = move |wrong| reader.world.fault(fault, wrong);
    let type_ = reader
        .evaluate(source, Instance::OWN, Environment::EMPTY, term)
        .await
        .map_err(refuse)?;
    Telescope::of(reader, type_).await.map_err(refuse)
}

/// That the declared type `type_` of a former of `parameters` parameters
/// is at least as many binders, then a sort.
#[waits]
fn former_shape<'w, 'b>(
    reader: Reader<'w, 'b>,
    fault: Asked,
    type_: Term,
    parameters: u32,
) -> Result<(), Refusal> {
    let world = reader.world;
    let refuse = move |wrong| world.fault(fault, wrong);
    let telescope = telescope_of(reader, fault, (fault.source, type_)).await?;
    if telescope.binders < parameters as usize {
        return Err(refuse(Wrong::FormerType));
    }
    let variables = reader.freeze(&variables_to(world, telescope.binders));
    let result = telescope.result(reader, variables).await.map_err(refuse)?;
    let result = reader.weak_head(result).await.map_err(refuse)?;
    match world.store.node(result) {
        Node::Sort { .. } => Ok(()),
        _ => Err(refuse(Wrong::FormerType)),
    }
}

/// The telescopes of the declared type `former_type` of a former and
/// `type_` of its constructor, the variables of the constructor's
/// binders, and the types of each of the `parameters` binders, as the
/// constructor and as the former state them, each with its context.
#[waits]
fn constructor_parameters<'w, 'b>(
    reader: Reader<'w, 'b>,
    fault: Asked,
    (former_type, type_): ((Source, Term), Term),
    parameters: usize,
) -> Result<
    (
        Telescope,
        Telescope,
        Vec<Value>,
        Vec<(Context, Value, Value)>,
    ),
    Refusal,
> {
    let world = reader.world;
    let refuse = move |wrong| world.fault(fault, wrong);
    let of_former = telescope_of(reader, fault, former_type).await?;
    let own = telescope_of(reader, fault, (fault.source, type_)).await?;
    if own.binders < parameters || of_former.binders < parameters {
        return Err(refuse(Wrong::ConstructorResult));
    }
    let variables = reader.freeze(&variables_to(world, own.binders));
    let mut context = Context::EMPTY;
    let mut pairs: &[(Context, Value, Value)] = &[];
    for index in 0..parameters {
        let expected = of_former
            .binder(reader, &variables[..index])
            .await
            .map_err(refuse)?;
        let found = own
            .binder(reader, &variables[..index])
            .await
            .map_err(refuse)?;
        pairs = reader.with(pairs, (context, found, expected));
        context = world.bind(context, found, None);
    }
    Ok((of_former, own, variables.to_vec(), pairs.to_vec()))
}

/// The result of the constructor `own`, its binders `variables`, at its
/// weak head.
#[waits]
fn constructor_result<'w, 'b>(
    reader: Reader<'w, 'b>,
    own: Telescope,
    variables: Array<Value>,
) -> Result<Value, Wrong> {
    let result = own.result(reader, variables.read(reader.world)).await?;
    reader.weak_head(result).await
}

/// That the declared type `type_` of an `external` has the shape its
/// attributes ask: `...` among the binders of a function type that runs;
/// `polarity` and `depth` before one that gives a sort, `polarity` naming
/// binders of a sort and `depth` a binder.
#[waits]
fn external_shape<'w, 'b>(
    reader: Reader<'w, 'b>,
    fault: Asked,
    type_: Term,
    (variadic, polarities, depth): (Option<u32>, Polarities, Option<u8>),
) -> Result<(), Refusal> {
    let world = reader.world;
    let refuse = move |wrong| world.fault(fault, wrong);
    let telescope = telescope_of(reader, fault, (fault.source, type_)).await?;
    if let Some(before) = variadic {
        let runs = matches!(telescope.closure, Some((Kind::Runs, _)));
        if !runs || before as usize > telescope.binders {
            return Err(refuse(Wrong::Malformed));
        }
    }
    if polarities == Polarities::MIXED && depth.is_none() {
        return Ok(());
    }
    let variables = reader.freeze(&variables_to(world, telescope.binders));
    let result = telescope.result(reader, variables).await.map_err(refuse)?;
    let result = reader.weak_head(result).await.map_err(refuse)?;
    if !matches!(world.store.node(result), Node::Sort { .. }) {
        return Err(refuse(Wrong::Attribute));
    }
    for position in 0..Polarities::BINDERS {
        if polarities.of(position) == Polarity::Mixed {
            continue;
        }
        let position = position as usize;
        if position >= telescope.binders {
            return Err(refuse(Wrong::Attribute));
        }
        let binder = telescope
            .binder(reader, &variables[..position])
            .await
            .map_err(refuse)?;
        let binder = reader.weak_head(binder).await.map_err(refuse)?;
        if !matches!(world.store.node(binder), Node::Sort { .. }) {
            return Err(refuse(Wrong::Attribute));
        }
    }
    if depth.is_some_and(|position| usize::from(position) >= telescope.binders) {
        return Err(refuse(Wrong::Attribute));
    }
    Ok(())
}

/// The variables of the first `count` levels.
fn variables_to(world: &World<'_>, count: usize) -> Vec<Value> {
    (0..count as u32)
        .map(|level| world.store.variable(level))
        .collect()
}

/// A member applied to arguments, where `value` is one: a `type` or a
/// constructor, or a member declared ahead given only arguments.
fn applied(world: &World<'_>, value: Value) -> Option<(Global, Vec<Value>)> {
    let store = &world.store;
    match store.node(value) {
        Node::Rigid {
            global, arguments, ..
        } => Some((global, store.list(arguments).to_vec())),
        Node::Waits {
            head: Head::Global(global, _),
            spine,
        } => {
            let mut arguments = Vec::new();
            for elimination in store.eliminations(spine) {
                let Elimination::Apply(given) = elimination else {
                    return None;
                };
                arguments.extend_from_slice(store.list(given));
            }
            Some((global, arguments))
        }
        _ => None,
    }
}
