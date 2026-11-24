//! Sequences (`language/syntax.md`, Blocks; `language/values.md`,
//! `loop`): statements, each typed under the names of those before it,
//! then a result under all of them. The statements are walked in a loop,
//! one question for each part, so a sequence of any length is one level
//! of the rule.
//!
//! - A binding's type is a type, and its value has it. Its name is bound
//!   with its value, so a type after it reads the value, but for a value
//!   that runs a call that is no term (below). That rule is one function
//!   of the value's answer (`binding_gives`), which the elaborator reads
//!   too, to bind the name where it makes holes.
//! - A statement that opens a value takes a tuple or a value of a `type`
//!   of one constructor apart: each name is a field, at the type of its
//!   binder under the fields before it. Where the value is a variable
//!   and the sequence is checked against a type, the fields are new
//!   variables and the variable is the constructor of them to the end of
//!   the sequence (a refinement, in the context), so that a `match` on a
//!   field refines what the variable's type reads. Otherwise each name is
//!   the projection of the value.
//! - A statement that takes a value apart is a `match` whose branch for
//!   its constructor is the rest of the sequence
//!   (`language/syntax.md`, Patterns in a binding): its other branches
//!   are those of `taking_apart.rs`, and the rest is checked as that branch
//!   is, under its fields and hypotheses. Its motive is the type it
//!   states, which the rest has and which fits the type of the sequence.
//!   The constructor it names must fit the type of the value.
//! - A join point (`language/values.md`, `loop`, The translation) is a
//!   function typed in its scope: its type is a function type, and its
//!   function is checked against it under the names before it and its
//!   own name, so it may call itself. Its name is bound with the join
//!   point as its value (`evaluate.rs`, `Head::Join`), and stands only as
//!   the function of a call (`World::join_point`). A label is a join point whose
//!   body is the rest of the sequence: its entry is the value of the
//!   sequence, under its name; its parameters are new variables, and the
//!   rest has the result of its type at them. Each call of a join point
//!   with an order inside its function goes down by it, one `unbounded`
//!   may not end, and the body of a label never calls it
//!   (`termination/`). A join point whose kind waits on a hole is of the
//!   kind of the code it stands in (`join_kind`). A join point that calls
//!   itself has no key
//!   (`constants.rs`, `loop_without_key`). A `ghost` binding holds nothing that may not
//!   end.
//!
//! A sequence inferred has the type of its result while every name it
//! binds has a value. A statement that takes a value apart, or a label,
//! states the type of the sequence where none is asked, before a name
//! with no value is bound: so a type found never names a variable bound
//! inside the sequence.
//!
//! A binding's mark fits the class of its type, and a proof opened or
//! taken apart gives data only where rule 4 lets it (`properties`). A
//! binding, or a statement that opens a value, whose value runs a call
//! that is no term makes its names new values, known only by their
//! types (`actions.rs`); nothing runs in a `ghost` binding.
//!
//! Time: one question for each part of each statement, and one
//! unification for each constructor a statement that takes a value apart
//! looks at. Space: the context, one node for each name.

use luminus_rules::{Array, Boxed, Feature, InRun, Refusal, ask, indices, region, require, waits};
use luminus_terms::{Ends, Form, SequenceStatement, Term};

use crate::World;
use crate::compile_time::decided;
use crate::convert::Comparison;
use crate::features::answers::{
    Binder, Event, Fields, Hold, Holding, Parts, Stands, absorb, answer, event, hold_of, place,
};
use crate::features::properties::Fit;
use crate::features::properties::proofs::Reading;
use crate::features::taking_apart::{
    Entry, Motive, constructor_branches, default_branch, enter, hypotheses, record_binders,
    taken_apart,
};
use crate::features::{self, Here, never_built};
use crate::questions::{Check, Infer};
use crate::values::{Closure, Global, Head, Instance, Node, Spine, StatementClosure, Value};
use crate::world::{Asked, Context, Standing, Typed, Variable, Wrong};

pub struct Sequences;
impl Feature for Sequences {}

#[waits]
pub(crate) fn infer_sequence<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    sequence(world.asked(question.0), world).await
}

#[waits]
pub(crate) fn check_sequence<'w, 'b>(
    question: Check,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    sequence(world.asked(question.0), world).await
}

/// What the type of the sequence is, as far as its statements are read.
#[derive(Clone, Copy, Debug)]
enum Ending {
    /// None is known yet: the type is that of the result, and every name
    /// bound so far has a value.
    Found,
    /// The type of the sequence, and the type the rest of it has.
    Checked { sequence: Value, rest: Value },
}

/// The question of the sequence, read in `context`.
fn at(asked: Asked, context: Context) -> Asked {
    Asked {
        context,
        expected: None,
        ..asked
    }
}

/// What a binding of a sequence gives its name (`language/syntax.md`,
/// Blocks): a new value, known only by its type, where its value runs a
/// call that is no term and the binding is not `ghost`; its value
/// otherwise. The rule of the binding, read off the answer of its value,
/// `value`: the elaborator reads it there too, to write what a hole's
/// scope binds the name to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Gives {
    Value,
    NewValue,
}

/// What a binding marked `mark`, whose value answered `value`, gives its
/// name. O(1).
pub fn binding_gives(world: &World<'_>, value: Typed, mark: Option<luminus_terms::Class>) -> Gives {
    match world.answer(value).acting.new_value && mark != Some(luminus_terms::Class::Ghost) {
        true => Gives::NewValue,
        false => Gives::Value,
    }
}

#[waits]
fn sequence<'w, 'b>(asked: Asked, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let here = Here::new(world, asked);
    let Form::Sequence { statements, result } = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let store = &world.store;
    let mut ending = match asked.expected {
        Some(expected) => Ending::Checked {
            sequence: expected,
            rest: expected,
        },
        None => Ending::Found,
    };
    let mut context = asked.context;
    // The values opened, each with where it was opened: what is read out
    // of a proof is asked of the type of the sequence (`properties`).
    let mut opened_values = Array::new();
    let mut cursor = statements.start().word();
    let mut before = 0;
    // What the statements placed; a statement that takes a value apart
    // starts a frame, its rest a branch of what came before it, which
    // closes where the sequence ends.
    let mut parts = Parts::default();
    let mut frames: Array<Frame> = Array::new();
    let standing = asked.standing;
    while let Some((statement, next)) = statements.read(statements.at(cursor)) {
        let inside = Here::new(world, at(asked, context)).in_run(region().await);
        match statement {
            SequenceStatement::Bind {
                type_,
                value,
                mark,
                constant,
                ..
            } => {
                let (declared, placed) = a_type(inside.asked, (parts, type_), world).await?;
                parts = placed;
                if let Some(mark) = mark {
                    let at = inside.part(type_, context, None);
                    require(world.fits(at, declared, context, Fit::Mark(mark)), &[], ()).await;
                }
                // A `ghost` binding is erased, and the checker computes a
                // constant: nothing is counted in either.
                let ghost = mark == Some(luminus_terms::Class::Ghost) || constant;
                let answered = ask(world.check(Asked {
                    standing: if ghost { Standing::Erased } else { standing },
                    ..inside.part(value, context, Some(declared))
                }))
                .await?;
                let typed = parts.part(answered);
                // The checker computes a constant where code runs
                // (`constants.rs`).
                if constant && standing == Standing::Runs {
                    ask(world.computed(inside.part(value, context, Some(declared)))).await?;
                }
                let hold = match standing {
                    Standing::Erased => Hold::Ghost,
                    _ => hold_of(inside.asked, (declared, context, mark, standing), world).await?,
                };
                if standing == Standing::Runs && hold != Hold::Ghost && !constant {
                    let at = inside.part(type_, context, None);
                    require(world.fits(at, declared, context, Fit::InProgram), &[], ()).await;
                }
                let ghost = mark == Some(luminus_terms::Class::Ghost);
                let stands = Stands::Bound {
                    hold,
                    type_: declared,
                    ghost,
                    constant,
                };
                parts = place(inside.asked, (parts, typed, stands), world).await?;
                let ends = standing != Standing::Erased
                    && never_built(inside.asked, (declared, context), world).await?;
                // A sequence whose type is found from its result names no
                // new value, so that its type names no variable bound
                // inside it.
                let (variable, _) = parts.bound();
                let evaluated = match (binding_gives(world, answered, mark), ending) {
                    (Gives::NewValue, Ending::Found) => {
                        return Err(inside.refuse(Wrong::NewValueInside));
                    }
                    (Gives::NewValue, Ending::Checked { .. }) => None,
                    (Gives::Value, _) => {
                        let read = (context, value);
                        let bound = features::evaluated(inside.asked, read, world).await?;
                        Some(bound)
                    }
                };
                let level = world.depth(context);
                context = world.bind_variable(context, (declared, evaluated), variable);
                context = world.with_mark(context, mark);
                let binder = Binder {
                    level,
                    hold,
                    type_: declared,
                    context,
                    site: value,
                    ends,
                };
                let binders = Array::of([binder], world);
                parts = event(inside.asked, (parts, Event::Binds(binders)), world).await?;
            }
            SequenceStatement::Open { value, names } => {
                let typed = {
                    let answered = ask(world.infer(inside.part(value, context, None))).await?;
                    parts.part(answered)
                };
                let value_type = typed.type_(world);
                let start = world.depth(context);
                let stands = Stands::Opened {
                    start,
                    names: names.len() as u32,
                };
                parts = place(inside.asked, (parts, typed, stands), world).await?;
                opened_values = opened_values.with((inside.asked, value_type, context), world);
                let (variable, new_value) = parts.bound();
                let (count, refines) = (names.len(), matches!(ending, Ending::Checked { .. }));
                let at_context = context;
                let (after, record) = opened_statement(
                    inside,
                    (at_context, value, value_type),
                    (variable, count),
                    (refines, new_value),
                )
                .await?;
                context = after;
                let (constructor, parameters) = match record {
                    Some((constructor, parameters)) => (Some(constructor), parameters),
                    None => (None, 0),
                };
                let bound = Fields {
                    constructor,
                    parameters,
                    start,
                    count: names.len(),
                    context,
                    holding: Holding::Opened,
                    fresh: false,
                    reached: true,
                };
                parts = event(inside.asked, (parts, Event::Fields(bound)), world).await?;
            }
            SequenceStatement::Join {
                type_, value, ends, ..
            } => {
                // Its kind is required before its type is read, which reads
                // the kind.
                let stated = features::evaluated(inside.asked, (context, type_), world).await?;
                join_kind(inside.asked, stated, world).await?;
                let (declared, placed) = a_type(inside.asked, (parts, type_), world).await?;
                parts = placed;
                let level = world.depth(context);
                let name = store.value(Node::Waits {
                    head: Head::Join(store.statement(StatementClosure {
                        closure: Closure {
                            source: asked.source,
                            instance: Instance::OWN,
                            term: asked.term,
                            environment: world.environment(context),
                        },
                        cursor,
                        before,
                    })),
                    spine: Spine::NONE,
                });
                let named = world.bind(context, declared, Some(name));
                let function_type = features::weak_head(inside.asked, declared, world).await?;
                let Node::FunctionType { closure, .. } = store.node(function_type) else {
                    return Err(inside.refuse(Wrong::Mismatch {
                        found: None,
                        expected: declared,
                    }));
                };
                let reader = inside.reader();
                let count = reader.binders(closure);
                match ends {
                    Ends::Order(_) | Ends::Unbounded => {
                        let order = match ends {
                            Ends::Order(order) => {
                                if order.iter().any(|&position| position as usize >= count) {
                                    return Err(inside.refuse(Wrong::Malformed));
                                }
                                if !order.is_empty() {
                                    loop_without_key(inside, closure)?;
                                }
                                Some(Array::of(order.iter().copied(), world))
                            }
                            _ => {
                                loop_without_key(inside, closure)?;
                                None
                            }
                        };
                        let typed = {
                            let answered =
                                ask(world.check(inside.part(value, named, Some(declared)))).await?;
                            parts.part(answered)
                        };
                        let stands = Stands::JoinFunction {
                            level,
                            term: value,
                            order,
                        };
                        parts = place(inside.asked, (parts, typed, stands), world).await?;
                        // A call of it runs what its function mentions
                        // (`actions.rs`).
                        let (variable, _) = parts.bound();
                        context = world.bind_variable(context, (declared, Some(name)), variable);
                    }
                    Ends::Rest(parameters) => {
                        if parameters.len() != count {
                            return Err(inside.refuse(Wrong::Malformed));
                        }
                        // The entry jumps to the label; what follows is its
                        // body, which never calls it.
                        let (sequence, typed) = match ending {
                            Ending::Checked { rest, .. } => {
                                let typed =
                                    ask(world.check(inside.part(value, named, Some(rest)))).await?;
                                (rest, parts.part(typed))
                            }
                            Ending::Found => {
                                let typed =
                                    ask(world.infer(inside.part(value, named, None))).await?;
                                (world.answer(typed).type_, parts.part(typed))
                            }
                        };
                        let stands = Stands::LabelEntry {
                            level,
                            parameters: count as u32,
                        };
                        parts = place(inside.asked, (parts, typed, stands), world).await?;
                        let mut variables = Array::new();
                        let mut label_binders = Array::new();
                        context = named;
                        for index in indices(0..count) {
                            let type_ = reader
                                .binder_type(closure, variables.read(world))
                                .await
                                .map_err(|wrong| inside.refuse(wrong))?;
                            let level = world.depth(context);
                            let mark = world.binder_mark(closure, index);
                            let hold = match standing {
                                Standing::Erased => Hold::Ghost,
                                _ => {
                                    hold_of(inside.asked, (type_, context, mark, standing), world)
                                        .await?
                                }
                            };
                            variables = variables.with(store.variable(level), world);
                            context = world.with_mark(
                                world.bind_variable(context, (type_, None), Variable::PROGRAM),
                                mark,
                            );
                            let binder = Binder {
                                level,
                                hold,
                                type_,
                                context,
                                site: value,
                                ends: false,
                            };
                            label_binders = label_binders.with(binder, world);
                        }
                        parts = event(inside.asked, (parts, Event::Binds(label_binders)), world)
                            .await?;
                        let rest = reader
                            .result(closure, variables.read(world))
                            .await
                            .map_err(|wrong| inside.refuse(wrong))?;
                        ending = Ending::Checked { sequence, rest };
                    }
                }
            }
            SequenceStatement::Take {
                value,
                type_,
                constructor,
                names,
                hypotheses: stated,
                others,
                default,
            } => {
                let typed = {
                    let answered = ask(world.infer(inside.part(value, context, None))).await?;
                    parts.part(answered)
                };
                let value_type = typed.type_(world);
                parts = place(inside.asked, (parts, typed, Stands::TakenApart), world).await?;
                let at_context = context;
                let (whole, undecided) = taken_apart_value(inside, (at_context, value), standing)
                    .await
                    .map_err(|wrong| inside.refuse(wrong))?;
                // The rest is a branch on a path the checker may not decide
                // (`constants.rs`).
                if undecided {
                    context = world.branching(context);
                }
                let (motive, placed) = a_type(inside.asked, (parts, type_), world).await?;
                parts = placed;
                ending = match ending {
                    Ending::Found => Ending::Checked {
                        sequence: motive,
                        rest: motive,
                    },
                    Ending::Checked { sequence, rest } => {
                        require(
                            world.converts(inside.asked, (context, motive, rest, Comparison::Fits)),
                            &[],
                            (),
                        )
                        .await;
                        Ending::Checked {
                            sequence,
                            rest: motive,
                        }
                    }
                };
                let reading = Reading {
                    whole: value_type,
                    context,
                    read: motive,
                    read_context: context,
                    taken_apart: true,
                };
                ask(world.reads_proof(inside.asked, reading)).await?;
                let taken = taken_apart(inside, value_type).await?;
                let count = taken.constructor_count(world) as u32;
                let own = Array::of(others.iter().map(|(number, _)| number), world);
                if constructor >= count
                    || own
                        .read(world)
                        .iter()
                        .any(|&number| number >= count || number == constructor)
                {
                    return Err(inside.refuse(Wrong::Malformed));
                }
                let numbers = if default.is_some() {
                    own
                } else {
                    Array::of((0..count).filter(|&number| number != constructor), world)
                };
                let statement_asked = at(asked, context);
                let scrutinee = (whole, value_type);
                let mut branched = constructor_branches(
                    statement_asked,
                    parts.branch(),
                    taken,
                    numbers,
                    others,
                    scrutinee,
                    Motive::Constant(motive),
                    world,
                )
                .await?;
                if let Some(default) = default {
                    let excluded = {
                        let mut excluded = own.read(world).to_vec();
                        let place = excluded.partition_point(|&number| number < constructor);
                        excluded.insert(place, constructor);
                        Array::of(excluded, world)
                    };
                    let other = default_branch(
                        statement_asked,
                        (parts.branch(), taken),
                        excluded,
                        default,
                        scrutinee,
                        Motive::Constant(motive),
                        world,
                    )
                    .await?;
                    branched = Some(match branched {
                        Some(joined) => joined.join(world, other),
                        None => other,
                    });
                }
                // The rest of the sequence is the branch of the
                // constructor, which meets the others where it ends.
                let met = Event::Branches {
                    branches: branched.map(|branched| Boxed::new(branched, world)),
                    taken,
                    rest: true,
                };
                parts = event(statement_asked, (parts, met), world).await?;
                let entry = enter(inside, taken, constructor, scrutinee).await?;
                let Entry::Fits(entered) = entry else {
                    return Err(inside.refuse(Wrong::NeverFits));
                };
                if names.len() != entered.fields + stated.len() {
                    return Err(inside.refuse(Wrong::Hypothesis));
                }
                let fields = entered.fields;
                let (entered, placed) =
                    hypotheses(statement_asked, (parts, entered, stated), world).await?;
                parts = placed;
                let start = world.depth(context);
                // The rest of the sequence is the branch of the
                // constructor: a frame of its own.
                let mut rest = parts.branch();
                let bound = Fields {
                    constructor: taken.constructor(world, constructor),
                    parameters: taken.parameters,
                    start,
                    count: fields,
                    context: entered,
                    holding: Holding::Taken,
                    fresh: true,
                    reached: true,
                };
                rest = event(statement_asked, (rest, Event::Fields(bound)), world).await?;
                let frame = Frame {
                    outer: std::mem::replace(&mut parts, rest),
                    fields: (start, fields as u32),
                };
                frames = frames.with(frame, world);
                context = entered;
            }
        }
        before += statement.slots();
        cursor = next.word();
    }
    let inside = Here::new(world, at(asked, context)).in_run(region().await);
    let (type_, typed, type_context) = match ending {
        Ending::Found => {
            let typed = ask(world.infer(here.part(result, context, None))).await?;
            (world.answer(typed).type_, parts.part(typed), context)
        }
        Ending::Checked { sequence, rest } => {
            let typed = ask(world.check(here.part(result, context, Some(rest)))).await?;
            (sequence, parts.part(typed), asked.context)
        }
    };
    parts = place(inside.asked, (parts, typed, Stands::Value), world).await?;
    for opened in indices(0..opened_values.len()) {
        let (at, whole, opened_context) = opened_values.read(world)[opened];
        let reading = Reading {
            whole,
            context: opened_context,
            read: type_,
            read_context: type_context,
            taken_apart: true,
        };
        ask(world.reads_proof(at, reading)).await?;
    }
    // Each frame closes, innermost first, and meets the other branches
    // of its statement.
    for closed in indices(0..frames.len()) {
        let frame = frames.read(world)[frames.len() - 1 - closed];
        parts = event(asked, (parts, Event::Through(Some(frame.fields))), world).await?;
        parts = event(asked, (parts, Event::Close), world).await?;
        parts = absorb(asked, (frame.outer, parts), world).await?;
    }
    let parts = event(asked, (parts, Event::Close), world).await?;
    answer(asked, (parts, type_), world).await
}

/// What a statement that takes a value apart leaves to the end of the
/// sequence: what was placed before it, and the fields its rest binds,
/// by the first and how many.
#[derive(Clone, Copy, Debug)]
struct Frame {
    outer: Parts,
    fields: (u32, u32),
}

/// The constructor of the record `type_` is, where it is one.
#[waits]
fn record_constructor<'w, 'b>(
    world: &'w World<'b>,
    here: Here<'w, 'b>,
    type_: Value,
) -> Result<Option<(Global, usize)>, Refusal> {
    let head = here
        .reader()
        .read_type(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::Rigid { global, .. } = world.store.node(head) else {
        return Ok(None);
    };
    let declared = here
        .reader()
        .declaration_whole(global)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let block = world.source(global.source);
    let (Some((luminus_terms::Declaration::Former { parameters, .. }, _)), [member]) =
        (declared, block.constructors(global.member))
    else {
        return Ok(None);
    };
    Ok(Some((
        Global {
            source: global.source,
            member: *member,
        },
        parameters as usize,
    )))
}

/// That the type of a join point, `declared`, whose kind waits on a hole,
/// is of the kind of the code it stands in: a join point is code of the
/// function around it (`language/values.md`, `loop`, The translation), so
/// it runs where code runs, is tracked in a tracked function and erased
/// where nothing runs. Unification tells the hole. A kind written is the
/// kind written. O(1), beside the comparison.
#[waits]
fn join_kind<'w, 'b>(asked: Asked, declared: Value, world: &'w World<'b>) -> Result<(), Refusal> {
    let Node::Waits {
        head: Head::KindHole { closure, .. },
        ..
    } = world.store.node(declared)
    else {
        return Ok(());
    };
    let kind = match asked.standing {
        Standing::Runs => luminus_terms::Kind::Runs,
        Standing::Tracked => luminus_terms::Kind::Tracked,
        Standing::Erased => luminus_terms::Kind::Erased,
    };
    let stated = world.store.value(Node::FunctionType {
        kind: crate::values::FunctionKind::Is(kind),
        closure,
    });
    let same = (asked.context, declared, stated, Comparison::Same);
    require(world.converts(asked, same), &[], ()).await;
    Ok(())
}

/// The value of `term`, a type, read where `asked` stands, placed into
/// `parts`.
#[waits]
fn a_type<'w, 'b>(
    asked: Asked,
    (mut parts, term): (Parts, Term),
    world: &'w World<'b>,
) -> Result<(Value, Parts), Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let typed = {
        let answered = ask(world.infer(here.erased(term, here.asked.context))).await?;
        parts.part(answered)
    };
    let type_type = typed.type_(world);
    let parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let (_, value) = here
        .type_written(type_type, (here.asked.context, term))
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok((value, parts))
}

/// The context after a statement that opens `value`, of `value_type`,
/// read in `at_context`, into `count` names, the variable of the opened
/// value `variable` (`opened`); and the constructor of the record
/// `value_type` is, where it is one, whose fields the names are.
#[waits]
fn opened_statement<'w, 'b>(
    inside: Here<'w, 'b>,
    (at_context, value, value_type): (Context, Term, Value),
    (variable, count): (Variable, usize),
    (refines, new_value): (bool, bool),
) -> Result<(Context, Option<(Global, usize)>), Refusal> {
    let whole = inside
        .evaluate(at_context, value)
        .await
        .map_err(|wrong| inside.refuse(wrong))?;
    let context = opened(
        inside,
        (whole, value_type, variable),
        count,
        (refines, new_value),
    )
    .await?;
    // The names of a value that is no path are new binders, the value
    // taken apart (`uses.rs`).
    let record = record_constructor(inside.world, inside, value_type).await?;
    Ok((context, record))
}

/// The value of `value` read in `at_context`, and whether a statement
/// that stands where code runs takes it apart where the checker does not
/// compute it.
#[waits]
fn taken_apart_value<'w, 'b>(
    inside: Here<'w, 'b>,
    (at_context, value): (Context, Term),
    standing: Standing,
) -> Result<(Value, bool), Wrong> {
    let whole = inside.evaluate(at_context, value).await?;
    let runs = standing == Standing::Runs;
    Ok((whole, runs && !decided(inside.reader(), whole).await?))
}

/// The context after a statement that opens `whole`, of `type_`, into
/// `names` fields. `refines` says whether a variable opened is the
/// constructor of new variables, or each name the projection of it.
#[waits]
fn opened<'w, 'b>(
    here: Here<'w, 'b>,
    (whole, type_, facts): (Value, Value, Variable),
    names: usize,
    (refines, opaque): (bool, bool),
) -> Result<Context, Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    // An `Equal` is taken apart as what it stands for.
    let head = here
        .reader()
        .read_type(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    // The binders of the fields, the values read before the first, and
    // the value of a constructor applied to the fields.
    let (closure, parameters, constructor) = match store.node(head) {
        Node::TupleType(closure) => (closure, &[][..], None),
        Node::Rigid {
            global,
            instance,
            arguments,
        } => {
            let [member] = *world.source(global.source).constructors(global.member) else {
                return Err(refuse(Wrong::Malformed));
            };
            let constructor = Global {
                source: global.source,
                member,
            };
            // A constructor whose type is no function type has no fields.
            if reader.declared_binders(constructor).await.map_err(refuse)? == Some(0) {
                return match names {
                    0 => Ok(here.asked.context),
                    _ => Err(refuse(Wrong::Malformed)),
                };
            }
            let (closure, parameters) = record_binders(here, global, instance, arguments)
                .await
                .map(|(closure, parameters)| (closure, here.freeze(&parameters)))?;
            (closure, parameters, Some((constructor, instance)))
        }
        _ => return Err(refuse(Wrong::Malformed)),
    };
    if reader.binders(closure) != parameters.len() + names {
        return Err(refuse(Wrong::Malformed));
    }
    let variable = match store.node(
        here.weak_head(whole)
            .await
            .map_err(|wrong| here.refuse(wrong))?,
    ) {
        Node::Waits {
            head: Head::Variable(level),
            spine: Spine::NONE,
        } if refines => Some(level),
        _ => None,
    };
    // The fields of a new value are known only by their types: each is a
    // new variable.
    let fresh = variable.is_some() || opaque;
    let mut context = here.asked.context;
    let mut values = parameters;
    let first = values.len();
    for field in 0..names as u32 {
        let field_type = reader.binder_type(closure, values).await.map_err(refuse)?;
        let value = match fresh {
            true => store.variable(world.depth(context)),
            false => reader.project(whole, field).await.map_err(refuse)?,
        };
        let given = (!fresh).then_some(value);
        context = world.bind_variable(context, (field_type, given), facts.field(world, field));
        values = here.with(values, value);
    }
    let Some(level) = variable else {
        return Ok(context);
    };
    let constructed = match constructor {
        None => store.value(Node::Tuple(store.values(&values[first..]))),
        Some((global, instance)) => store.value(Node::Rigid {
            global,
            instance,
            arguments: store.values(values),
        }),
    };
    let refinements = store.refine(world.refinements(context), level, constructed);
    Ok(world.refine(context, refinements))
}

/// Refuses a key of the join point whose type's closure is `closure`,
/// which calls itself.
fn loop_without_key<R: Copy>(here: Here<'_, '_, R>, closure: Closure) -> Result<(), Refusal> {
    let world = here.world;
    let keyed = match world.source(closure.source).form(closure.term) {
        Form::FunctionType { binders, .. } => {
            (0..binders.len()).any(|index| binders.get(index).constant)
        }
        _ => false,
    };
    match keyed {
        true => Err(here.refuse(Wrong::UndecidedPath)),
        false => Ok(()),
    }
}
