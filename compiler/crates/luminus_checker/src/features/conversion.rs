//! Conversion as the rules ask it (`language/theory.md`, Conversion and
//! equality): that a type fits where another is asked (`fits`), that two
//! values are one (`same`), and what the comparison needs.
//!
//! Conversion (`convert.rs`) is a computation, which asks nothing, so it
//! answers what only a question can say as needs (`Need`), and the rule
//! that compared asks that they hold (`Holds`), named by the term that
//! needs them, so no rule can compare and drop them. No need is searched:
//!
//! - a fact about levels, and two mentions of one member that are one,
//!   are told to the block's table, which holds every fact told or
//!   refuses the block once its rules end (`table.rs`);
//! - two marks of one binder must hold a value of its type alike: a
//!   question of the class of the type (`Fit::Alike`);
//! - an equality of two function types or tuple types whose marks differ
//!   was read as `Empty` or as the row of its parts: the classes of the
//!   binders' types must say the binders are apart, or not, as the
//!   comparison took them (`TypeClass::apart`).
//!
//! A comparison that waits on answers not given yet (a layout, a
//! property of a type: `waiting.rs`) is taken up where it stopped once
//! each is asked (`Comparing`).
//!
//! Time: one comparison, then for each need a fact told or a question of
//! a class; an equality read by marks walks the binders of its two types
//! once.

use luminus_rules::{Feature, Question, Refusal, Value, ValueId, ask, rule};
use luminus_structures::Id;

use crate::World;
use crate::convert::{Comparison, Converting, Need, Residual, Same};
use crate::features::properties::class::TypeClass;
use crate::features::properties::{Fit, Property};
use crate::features::{Here, computed, property_at};
use crate::values::{Node, Value as Valued};
use crate::waiting::{Budget, Work};
use crate::world::{Asked, Context, Wrong};

pub struct Conversion;
impl Feature for Conversion {}

/// That the needs hold, as the question of a term needs them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Holds(Id<Asked>, Id<Box<[Need]>>);

impl Value for Holds {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()) | u64::from(self.1.word()) << 32)
    }
    fn of(id: ValueId) -> Holds {
        Holds(
            Id::from_word(id.0 as u32).expect("a question"),
            Id::from_word((id.0 >> 32) as u32).expect("a list of needs"),
        )
    }
}

impl Question for Holds {
    type Answer = ();
    type Owner = Conversion;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// That the needs `needs`, which the question `asked` needs, hold.
#[rule]
pub(crate) fn require<'b>(
    asked: Asked,
    needs: Vec<Need>,
    world: &World<'b>,
) -> Result<(), Refusal> {
    if needs.is_empty() {
        return Ok(());
    }
    let question = Holds(world.asked.intern(asked), world.needs.intern(needs.into()));
    ask(question).await
}

/// That `found` fits where `expected` is asked, at `context`, and what
/// that needs.
#[rule]
pub(crate) fn fits<'b>(
    asked: Asked,
    (context, found, expected): (Context, Valued, Valued),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let needs = compared(asked, (context, found, expected, Comparison::Fits), world).await?;
    require(asked, needs, world).await
}

/// That `found` is `expected`, at `context`, and what that needs.
#[rule]
pub(crate) fn same<'b>(
    asked: Asked,
    (context, found, expected): (Context, Valued, Valued),
    world: &World<'b>,
) -> Result<(), Refusal> {
    let needs = compared(asked, (context, found, expected, Comparison::Same), world).await?;
    require(asked, needs, world).await
}

/// What the comparison of `found` with `expected` at `context` needs,
/// where it holds: one step of the rule (`waiting.rs`, `settled`), whose
/// state is where the comparison stands. A comparison that waits on
/// answers the rule holds no reply to is taken up where it stopped once
/// the step is taken again with them (`Comparing`).
#[rule]
fn compared<'b>(
    asked: Asked,
    (context, found, expected, comparison): (Context, Valued, Valued, Comparison),
    world: &World<'b>,
) -> Result<Vec<Need>, Refusal> {
    let here = Here::new(world, asked);
    let reader = here.reader_in(context);
    let depth = world.depth(context);
    let mut comparing = Comparing::Begun;
    let step = move |work: &mut Work<'_>| match &comparing {
        Comparing::Begun => {
            let mut converting = Converting::new(reader);
            let same = converting.same(work, depth, found, expected, comparison)?;
            let needs = converting.needs();
            comparing = Comparing::Resolving(Vec::new(), Residual::of_same(same, needs));
            comparing.resolve(world, work)
        }
        _ => comparing.resolve(world, work),
    };
    let (_, holds) = computed(asked, Budget::new(), step, world).await?;
    holds.ok_or_else(|| {
        here.refuse(Wrong::Mismatch {
            found: Some(found),
            expected,
        })
    })
}

/// Where a comparison stands: begun, being taken up where it waits (the
/// lists of parts being read, each with whether every part or the first
/// that holds gives the answer, the part read, and the needs so far; and
/// the part to read next), or ended with what it needs where it holds.
#[derive(Clone)]
enum Comparing {
    Begun,
    Resolving(Vec<(Vec<Residual>, bool, usize, Vec<Need>)>, Residual),
    Ended(Option<Vec<Need>>),
}

impl Comparing {
    /// The comparison read on from where it stands, as far as the
    /// replies the rule holds go: each comparison that stopped is taken
    /// up where it stopped (`convert.rs`, `Stopped`). What it needs where
    /// it ended, none where it does not hold; where it waits on a
    /// question, the work wants it, and what this gives is not read.
    fn resolve(
        &mut self,
        world: &World<'_>,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Need>>, Wrong> {
        loop {
            let (frames, next) = match self {
                Comparing::Ended(holds) => return Ok(holds.clone()),
                Comparing::Begun => return Ok(None),
                Comparing::Resolving(frames, next) => (frames, next),
            };
            let (same, needs) = match next.clone() {
                Residual::Needs(needs) => (Same::Yes, needs),
                Residual::All(parts) if parts.is_empty() => (Same::Yes, Vec::new()),
                Residual::Any(parts) if parts.is_empty() => (Same::No, Vec::new()),
                Residual::All(parts) => {
                    *next = parts[0].clone();
                    frames.push((parts, true, 0, Vec::new()));
                    continue;
                }
                Residual::Any(parts) => {
                    *next = parts[0].clone();
                    frames.push((parts, false, 0, Vec::new()));
                    continue;
                }
                Residual::Stopped(stopped) => {
                    let waited = work.waited();
                    let (same, needs) = stopped.resume(world, work);
                    // Still waiting: the step is taken again with the reply.
                    if work.waited() != waited {
                        if let Ok(Same::Waits(residual)) = same {
                            *next = residual;
                        }
                        return Ok(None);
                    }
                    (same?, needs)
                }
                Residual::Rest(rest) => {
                    let waited = work.waited();
                    let (same, needs) = rest.resume(world, work);
                    if work.waited() != waited {
                        if let Ok(Same::Waits(residual)) = same {
                            *next = residual;
                        }
                        return Ok(None);
                    }
                    (same?, needs)
                }
            };
            let mut answer = match same {
                Same::Yes => Some(needs),
                Same::No => None,
                Same::Waits(residual) => {
                    *next = residual;
                    continue;
                }
            };
            // The answer handed up to the lists it is a part of.
            loop {
                let Some((parts, every, at, needs)) = frames.last_mut() else {
                    *self = Comparing::Ended(answer.clone());
                    return Ok(answer);
                };
                match (answer, *every) {
                    (Some(part), true) => {
                        needs.extend(part);
                        *at += 1;
                        if let Some(part) = parts.get(*at) {
                            *next = part.clone();
                            break;
                        }
                        answer = Some(std::mem::take(needs));
                    }
                    (None, false) => {
                        *at += 1;
                        if let Some(part) = parts.get(*at) {
                            *next = part.clone();
                            break;
                        }
                        answer = None;
                    }
                    (holds, _) => answer = holds,
                }
                frames.pop();
            }
        }
    }
}

#[rule]
pub(crate) fn holds<'b>(question: Holds, world: &World<'b>) -> Result<(), Refusal> {
    let asked = world.asked(question.0);
    let needs = world.needs.get(question.1).to_vec();
    for need in needs {
        match need {
            Need::Level(fact) => world.tell_at_most(asked, fact),
            Need::One {
                global,
                left,
                right,
                kind,
            } => world.tell_one(asked, (global, left, right, kind)),
            Need::Alike {
                type_,
                context,
                marks,
            } => ask(world.fits(asked, type_, context, Fit::Alike(marks.0, marks.1))).await?,
            Need::Apart {
                left,
                right,
                context,
                apart,
            } => {
                if apart_by_marks(asked, (left, right, context), world).await? != Some(apart) {
                    return Err(world.fault(asked, Wrong::MarksDiffer));
                }
            }
        }
    }
    Ok(())
}

/// Whether two function types or two tuple types, read in `context`, are
/// apart by the marks of their binders: some binder whose two marks hold
/// its values otherwise, each read at the class of its own type under
/// the binders of its side before it. None where no binder is apart and
/// a class is not known.
#[rule]
fn apart_by_marks<'b>(
    asked: Asked,
    (left, right, context): (Valued, Valued, Context),
    world: &World<'b>,
) -> Result<Option<bool>, Refusal> {
    let here = Here::new(world, asked);
    let reader = here.reader_in(context);
    let step = move |work: &mut Work<'_>| {
        Ok((
            reader.weak_head(work, left)?,
            reader.weak_head(work, right)?,
        ))
    };
    let (mut budget, (left, right)) = computed(asked, Budget::new(), step, world).await?;
    let (one, other) = match (world.store.node(left), world.store.node(right)) {
        (Node::FunctionType { closure: one, .. }, Node::FunctionType { closure: other, .. })
        | (Node::TupleType(one), Node::TupleType(other)) => (one, other),
        _ => return Ok(Some(false)),
    };
    let count = reader.binders(one).min(reader.binders(other));
    let depth = world.depth(context);
    let (mut one_context, mut other_context) = (context, context);
    let mut variables = Vec::with_capacity(count);
    let mut answer = Some(false);
    for index in 0..count {
        let before = variables.clone();
        let step = move |work: &mut Work<'_>| {
            Ok((
                reader.binder_type(work, one, &before)?,
                reader.binder_type(work, other, &before)?,
            ))
        };
        let (one_type, other_type);
        (budget, (one_type, other_type)) = computed(asked, budget, step, world).await?;
        let marks = (
            reader.binder_mark(one, index),
            reader.binder_mark(other, index),
        );
        if marks.0 != marks.1 {
            let one_class = TypeClass::of_word(
                property_at(asked, (Property::Class, one_type, one_context), world).await?,
            );
            let other_class = TypeClass::of_word(
                property_at(asked, (Property::Class, other_type, other_context), world).await?,
            );
            match TypeClass::apart((marks.0, one_class), (marks.1, other_class)) {
                Some(true) => return Ok(Some(true)),
                Some(false) => {}
                None => answer = None,
            }
        }
        one_context = world.bind(one_context, one_type, None);
        other_context = world.bind(other_context, other_type, None);
        variables.push(world.store.variable(depth + index as u32));
    }
    Ok(answer)
}

#[cfg(test)]
mod tests {
    use luminus_terms::{Binder, Block, Class, Default, Kind, Target, Term, TermBuilder};

    use crate::world::Wrong;
    use crate::{Verdict, admit};

    fn binder(type_: Term, mark: Option<Class>) -> Binder {
        Binder {
            type_,
            name: None,
            mark,
            constant: false,
            default: Default::Written,
        }
    }

    /// A block of a `free type` `Word` and a function that gives its
    /// argument `f: function (a: Word) -> Word` back where `function (a:
    /// MARK Word) -> Word` is asked: conversion compares the two types.
    fn given_back(mark: Option<Class>) -> Block {
        let mut builder = TermBuilder::new();
        let [word, given] = std::array::from_fn(|_| builder.reserve());
        let free = builder.sort(Some(Class::Free), None);
        builder.former(word, free, 0, None);
        let arrow = |builder: &mut TermBuilder, mark| {
            let word_type = builder.mention(Target::Own(word), None);
            let argument = builder.bind();
            let result = builder.mention(Target::Own(word), None);
            builder.function_type(Kind::Runs, &[(argument, binder(word_type, mark))], result)
        };
        let taken = arrow(&mut builder, None);
        let function = builder.bind();
        let asked = arrow(&mut builder, mark);
        let type_ = builder.function_type(Kind::Erased, &[(function, binder(taken, None))], asked);
        let taken = arrow(&mut builder, None);
        let function = builder.bind();
        let body = builder.variable(function);
        let body = builder.function(Kind::Erased, &[(function, binder(taken, None))], body);
        builder.define(given, type_, body);
        builder.close_cycle(&[(given, &[], Box::default())]);
        builder.freeze().unwrap()
    }

    #[test]
    fn a_mark_that_holds_the_value_otherwise_is_another_type() {
        let verdict = admit(&given_back(Some(Class::Ghost)));
        assert!(
            matches!(&verdict, Verdict::Refused(fault) if fault.wrong == Wrong::MarksDiffer),
            "{verdict:?}"
        );
    }

    #[test]
    fn a_mark_that_changes_nothing_is_the_same_type() {
        assert_eq!(admit(&given_back(None)), Verdict::Admitted);
        assert_eq!(admit(&given_back(Some(Class::Free))), Verdict::Admitted);
    }
}
