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

use luminus_rules::{Feature, Question, Refusal, Value as RuleValue, ValueId, ask, rule};
use luminus_terms::{Declaration, Kind, Member, Polarities, Polarity, Read};

use crate::World;
use crate::evaluate::{Budget, Reader, Work};
use crate::features::Here;
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, Refinements, Source, Value,
};
use crate::world::{Asked, Clock, Context, Wrong};

pub struct Declarations;
impl Feature for Declarations {}

/// That a member's type has the shape its declaration asks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Shape(pub Member);

impl RuleValue for Shape {
    fn id(self) -> ValueId {
        ValueId(self.0.index() as u64)
    }
    fn of(id: ValueId) -> Shape {
        Shape(Member::of_index(id.0 as usize))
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
#[derive(Clone, Copy)]
struct Telescope {
    closure: Option<(Kind, Closure)>,
    binders: usize,
    whole: Value,
}

impl Telescope {
    fn of(reader: Reader<'_, '_>, work: &mut Work<'_>, type_: Value) -> Result<Telescope, Wrong> {
        let whole = reader.weak_head(work, type_)?;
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
    fn binder(
        &self,
        reader: Reader<'_, '_>,
        work: &mut Work<'_>,
        before: &[Value],
    ) -> Result<Value, Wrong> {
        let (_, closure) = self.closure.ok_or(Wrong::Malformed)?;
        reader.binder_type(work, closure, before)
    }

    /// The result, every binder given.
    fn result(
        &self,
        reader: Reader<'_, '_>,
        work: &mut Work<'_>,
        binders: &[Value],
    ) -> Result<Value, Wrong> {
        match self.closure {
            Some((_, closure)) => reader.result(work, closure, binders),
            None => Ok(self.whole),
        }
    }
}

#[rule]
pub(crate) fn shape<'b>(question: Shape, world: &World<'b>) -> Result<(), Refusal> {
    let member = question.0;
    let block = world.block;
    let malformed = move || world.member_fault(member, Wrong::Malformed);
    let written = block.written(member).ok_or_else(malformed)?;
    let declaration = block.declaration(member).ok_or_else(malformed)?;
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    // A declared type is read where nothing runs.
    let at = move |context| Asked {
        term: declaration.type_(),
        context,
        expected: None,
        member,
        clock,
        standing: crate::features::uses::Standing::Erased,
    };
    let reader = Reader {
        world,
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let refuse = move |wrong| world.fault(at(Context::EMPTY), wrong);
    let mut budget = Budget::new();
    let telescope_of = move |budget: &mut Budget, term| -> Result<Telescope, Refusal> {
        let type_ = reader
            .evaluate(
                &mut budget.work(),
                Source::Work,
                Instance::OWN,
                Environment::EMPTY,
                term,
            )
            .map_err(refuse)?;
        Telescope::of(reader, &mut budget.work(), type_).map_err(refuse)
    };
    match declaration {
        Declaration::Former {
            type_, parameters, ..
        } => {
            let telescope = telescope_of(&mut budget, type_)?;
            if telescope.binders < parameters as usize {
                return Err(refuse(Wrong::FormerType));
            }
            let variables = variables_to(world, telescope.binders);
            let result = telescope
                .result(reader, &mut budget.work(), &variables)
                .map_err(refuse)?;
            let result = reader
                .weak_head(&mut budget.work(), result)
                .map_err(refuse)?;
            match world.store.node(result) {
                Node::Sort { .. } => Ok(()),
                _ => Err(refuse(Wrong::FormerType)),
            }
        }
        Declaration::Constructor { type_, former, .. } => {
            let Some(Declaration::Former {
                type_: former_type,
                parameters,
                ..
            }) = block.declaration(former)
            else {
                return Err(malformed());
            };
            let parameters = parameters as usize;
            let of_former = telescope_of(&mut budget, former_type)?;
            let own = telescope_of(&mut budget, type_)?;
            if own.binders < parameters || of_former.binders < parameters {
                return Err(refuse(Wrong::ConstructorResult));
            }
            let variables = variables_to(world, own.binders);
            let mut context = Context::EMPTY;
            for index in 0..parameters {
                let before = &variables[..index];
                let expected = of_former
                    .binder(reader, &mut budget.work(), before)
                    .map_err(refuse)?;
                let found = own
                    .binder(reader, &mut budget.work(), before)
                    .map_err(refuse)?;
                // Of the same type, at the same levels: each fits where
                // the other is asked.
                let here = Here::new(world, at(context));
                for (found, expected) in [(found, expected), (expected, found)] {
                    let needed = here.fits(&mut budget, context, found, expected)?;
                    if let Some(holds) = needed.question() {
                        ask(holds).await?;
                    }
                }
                context = world.bind(context, found, None);
            }
            let result = own
                .result(reader, &mut budget.work(), &variables)
                .map_err(refuse)?;
            let result = reader
                .weak_head(&mut budget.work(), result)
                .map_err(refuse)?;
            let own_former = Global {
                source: Source::Work,
                member: former,
            };
            let is_former_at = applied(world, result).is_some_and(|(global, arguments)| {
                global == own_former
                    && arguments.len() == of_former.binders
                    && arguments[..parameters] == variables[..parameters]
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
            let telescope = telescope_of(&mut budget, type_)?;
            if let Some(before) = variadic {
                let runs = matches!(telescope.closure, Some((Kind::Runs, _)));
                if !runs || before as usize > telescope.binders {
                    return Err(refuse(Wrong::Malformed));
                }
            }
            if polarities == Polarities::MIXED && depth.is_none() {
                return Ok(());
            }
            let variables = variables_to(world, telescope.binders);
            let is_sort = move |budget: &mut Budget, type_| -> Result<bool, Refusal> {
                let type_ = reader
                    .weak_head(&mut budget.work(), type_)
                    .map_err(refuse)?;
                Ok(matches!(world.store.node(type_), Node::Sort { .. }))
            };
            let result = telescope
                .result(reader, &mut budget.work(), &variables)
                .map_err(refuse)?;
            if !is_sort(&mut budget, result)? {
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
                    .binder(reader, &mut budget.work(), &variables[..position])
                    .map_err(refuse)?;
                if !is_sort(&mut budget, binder)? {
                    return Err(refuse(Wrong::Attribute));
                }
            }
            if depth.is_some_and(|position| usize::from(position) >= telescope.binders) {
                return Err(refuse(Wrong::Attribute));
            }
            Ok(())
        }
        Declaration::Declared { .. } | Declaration::Definition { .. } => Ok(()),
    }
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
