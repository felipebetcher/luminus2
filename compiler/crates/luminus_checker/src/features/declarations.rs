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

use luminus_rules::{
    Array, Feature, InRun, Question, Refusal, Value as RuleValue, ValueId, indices, region,
    require, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Declaration, Kind, Known, Polarities, Polarity, Term};

use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::features::Here;
use crate::features::block::Declaring;
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, Refinements, Source, Value,
};
use crate::world::{Asked, Context, Wrong};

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
                closure: Some((reader.kind(kind).await?, closure)),
                binders: reader.binders(closure),
                whole: whole.value(),
            },
            _ => Telescope {
                closure: None,
                binders: 0,
                whole: whole.value(),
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

#[waits]
pub(crate) fn shape<'w, 'b>(question: Shape, world: &'w World<'b>) -> Result<(), Refusal> {
    let Declaring {
        member,
        declaration,
        source,
        clock,
    } = *world.declarings.get(question.0);
    let malformed = move || world.member_fault(member, Wrong::Malformed);
    // A declared type is read where nothing runs.
    let at = move |context| Asked {
        term: declaration.type_(),
        source,
        context,
        expected: None,
        member,
        clock,
        whole: None,
    };
    let fault = at(Context::EMPTY);
    let here = Here::new(world, fault).in_run(region().await);
    let reader = Reader {
        world,
        region: here.region,
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
        reading: crate::evaluate::Reading::Opened,
    };
    let refuse = move |wrong| here.refuse(wrong);
    match declaration {
        Declaration::Former {
            type_, parameters, ..
        } => {
            former_shape(reader, fault, type_, parameters).await?;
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
                clock,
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
            let (of_former, own, variables, pairs) = {
                let (of_former, own, variables, pairs) = constructor_parameters(
                    reader,
                    fault,
                    ((former_source, former_type), type_),
                    parameters,
                )
                .await?;
                let (variables, pairs) = (Array::of(variables, world), Array::of(pairs, world));
                (of_former, own, variables, pairs)
            };
            // Of the same type, at the same levels: each fits where the
            // other is asked.
            for pair in indices(0..pairs.len()) {
                let (context, found, expected) = pairs.read(world)[pair];
                for side in indices(0..2) {
                    let (found, expected) = [(found, expected), (expected, found)][side];
                    require(
                        world.converts(at(context), (context, found, expected, Comparison::Fits)),
                        &[],
                        (),
                    )
                    .await;
                }
            }
            let result = constructor_result(reader, own, variables).await;
            let result = result.map_err(refuse)?;
            let own_former = Global {
                source: Source::Work,
                member: former,
            };
            let arguments = match applied(world, result) {
                Some((global, arguments))
                    if global == own_former && arguments.len() == of_former.binders =>
                {
                    Array::of(arguments, world)
                }
                _ => return Err(refuse(Wrong::ConstructorResult)),
            };
            // Each parameter is its variable: a comparison, read where the
            // constructor's binders are bound, so a parameter the result
            // leaves out is told it, as unification tells any hole.
            let mut context = Context::EMPTY;
            for index in indices(0..own.binders) {
                let type_ = own
                    .binder(reader, &variables.read(world)[..index])
                    .await
                    .map_err(refuse)?;
                context = world.bind(context, type_, None);
            }
            for index in indices(0..parameters) {
                let argument = arguments.read(world)[index];
                let variable = variables.read(world)[index];
                let same = (context, argument, variable, Comparison::Same);
                require(world.converts(at(context), same), &[], ()).await;
            }
            Ok(())
        }
        Declaration::External {
            type_,
            variadic,
            polarities,
            depth,
            ..
        } => {
            external_shape(reader, fault, type_, (variadic, polarities, depth)).await?;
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
    reader
        .weak_head(result)
        .await
        .map(crate::values::WeakHead::value)
}

/// That the declared type `type_` of an `external` has the shape its
/// attributes ask: `...` among the binders of a function type that runs;
/// `polarity` and `depth` before one that gives a sort, `polarity` naming
/// binders of a sort and `depth` a binder of the `Natural` or of the
/// bound of a mask.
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
    if let Some(position) = depth {
        let position = usize::from(position);
        if position >= telescope.binders {
            return Err(refuse(Wrong::Attribute));
        }
        let binder = telescope
            .binder(reader, &variables[..position])
            .await
            .map_err(refuse)?;
        if !depth_binder(reader, binder).await.map_err(refuse)? {
            return Err(refuse(Wrong::Attribute));
        }
    }
    Ok(())
}

/// Whether `binder`, the type of the binder `#[depth(binder)]` names, is
/// the `Natural` or the bound of a mask (`language/proofs.md`, Depth): a
/// `type` of two constructors, the first of no field and the second of
/// one `Natural`.
#[waits]
fn depth_binder<'w, 'b>(reader: Reader<'w, 'b>, binder: Value) -> Result<bool, Wrong> {
    let world = reader.world;
    let natural = move |value: Value| {
        reader
            .applied(value)
            .is_some_and(|(head, ..)| reader.known(head) == Some(Known::Natural))
    };
    let binder = reader.weak_head(binder).await?;
    if natural(binder.value()) {
        return Ok(true);
    }
    let (former, instance, arguments) = match reader.applied(binder.value()) {
        Some((former, instance, arguments)) => (former, instance, reader.freeze(&arguments)),
        None => return Ok(false),
    };
    let Some((Declaration::Former { parameters, .. }, _)) = reader.declaration(former).await?
    else {
        return Ok(false);
    };
    let parameters = parameters as usize;
    let [none, one] = world.source(former.source).constructors(former.member)[..] else {
        return Ok(false);
    };
    let mut field = None;
    for index in indices(0..2) {
        let member = [none, one][index];
        let constructor = Global {
            source: former.source,
            member,
        };
        let declared = reader.declared_type(constructor, instance).await?;
        let telescope = Telescope::of(reader, declared).await?;
        if telescope.binders != parameters + index || arguments.len() < parameters {
            return Ok(false);
        }
        if index == 1 {
            field = Some(telescope.binder(reader, &arguments[..parameters]).await?);
        }
    }
    let Some(field) = field else {
        return Ok(false);
    };
    let field = reader.weak_head(field).await?;
    Ok(natural(field.value()))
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
    match store.node_as_it_stands(value) {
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
