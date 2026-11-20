//! Sequences (`language/syntax.md`, Blocks; `language/values.md`,
//! `loop`): statements, each typed under the names of those before it,
//! then a result under all of them. The statements are walked in a loop,
//! one question for each part, so a sequence of any length is one level
//! of the rule.
//!
//! - A binding's type is a type, and its value has it. Its name is bound
//!   with its value, so a type after it reads the value, but for a value
//!   that runs a call that is no term (below).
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
//!   are those of `matches.rs`, and the rest is checked as that branch
//!   is, under its fields and hypotheses. Its motive is the type it
//!   states, which the rest has and which fits the type of the sequence.
//!   The constructor it names must fit the type of the value.
//! - A join point (`language/values.md`, `loop`, The translation) is a
//!   function typed in its scope: its type is a function type, and its
//!   function is checked against it under the names before it and its
//!   own name, so it may call itself. Its name is bound with the join
//!   point as its value (`evaluate.rs`, `Head::Join`), and stands only as
//!   the function of a call (`join_point`). A label is a join point whose
//!   body is the rest of the sequence: its entry is the value of the
//!   sequence, under its name; its parameters are new variables, and the
//!   rest has the result of its type at them. Each call of a join point
//!   with an order inside its function goes down by it, one `unbounded`
//!   may not end, and the body of a label never calls it
//!   (`termination.rs`). A join point that calls itself has no key
//!   (`constants.rs`). A `ghost` binding holds nothing that may not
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

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Ends, Form, Read, SequenceStatement, Term};

use crate::World;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::actions::{self, Bound};
use crate::features::constants;
use crate::features::functions::in_program;
use crate::features::held::Held;
use crate::features::matches::{
    Entry, Motive, constructor_branches, default_branch, enter, hypotheses, taken_apart,
};
use crate::features::matches::{TakenApart, TakenUse, branch_binders, looks_at, scrutinee_hold};
use crate::features::properties::Fit;
use crate::features::properties::binders_of;
use crate::features::properties::proofs::Reading;
use crate::features::termination::{self, Labels, Reached, Reaching};
use crate::features::tuples::record_binders;
use crate::features::uses::{
    Alias, Binder, Counting, Hold, Path, Place, Standing, close, hold_of, never_built,
};
use crate::questions::{Check, Infer};
use crate::values::{
    Closure, Global, Head, Instance, Node, Source, Spine, StatementClosure, Value,
};
use crate::world::{Asked, Context, Typed, Wrong};

pub struct Sequences;
impl Feature for Sequences {}

#[rule]
pub(crate) fn infer_sequence<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    sequence(world.asked(question.0), world).await
}

#[rule]
pub(crate) fn check_sequence<'b>(question: Check, world: &World<'b>) -> Result<Typed, Refusal> {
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

#[rule]
fn sequence<'b>(asked: Asked, world: &World<'b>) -> Result<Typed, Refusal> {
    let here = Here::new(world, asked);
    let Form::Sequence { statements, result } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let store = &world.store;
    let mut budget = Budget::new();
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
    let mut opened_values = Vec::new();
    let mut cursor = statements.start().word();
    let mut before = 0;
    // What the parts reached, each read against the labels bound before
    // it.
    let mut reaching = Reaching::default();
    let mut labels = Labels::default();
    // What the value of the sequence holds: what each of its ends holds.
    let mut held = Held::default();
    // What the statements used, and the binders they bound, which close
    // where the sequence ends; a statement that takes a value apart
    // starts a frame, its rest the branch of its constructor
    // (`uses.rs`).
    let mut counting = Counting::default();
    let mut binders: Vec<Binder> = Vec::new();
    let mut aliases: Vec<Alias> = Vec::new();
    let mut through: Option<Through> = None;
    let mut frames: Vec<Frame> = Vec::new();
    let standing = asked.standing;
    while let Some((statement, next)) = statements.read(statements.at(cursor)) {
        let inside = Here::new(world, at(asked, context));
        match statement {
            SequenceStatement::Bind {
                type_,
                value,
                mark,
                constant,
                ..
            } => {
                let (declared, reached) = a_type(inside.asked, type_, world).await?;
                labels.none_called(inside, reached)?;
                reaching.add_reached(world, reached);
                if let Some(mark) = mark {
                    let at = inside.part(type_, context, None);
                    ask(world.fits_class(at, declared, context, Fit::Mark(mark))).await?;
                }
                // A `ghost` binding is erased, and the checker computes a
                // constant: nothing is counted in either.
                let ghost = mark == Some(luminus_terms::Class::Ghost) || constant;
                let typed = ask(world.check(Asked {
                    standing: if ghost { Standing::Erased } else { standing },
                    ..inside.part(value, context, Some(declared))
                }))
                .await?;
                // The checker computes a constant where code runs
                // (`constants.rs`).
                if constant && standing == Standing::Runs {
                    constants::computed(inside.part(value, context, Some(declared)), world).await?;
                }
                let hold = match standing {
                    Standing::Erased => Hold::Ghost,
                    _ => hold_of(inside.asked, (declared, context, mark, standing), world).await?,
                };
                if standing == Standing::Runs && hold != Hold::Ghost && !constant {
                    let at = inside.part(type_, context, None);
                    in_program(at, (declared, context), world).await?;
                }
                let flows = counting.add(world, typed);
                counting.place(inside, flows, Place::Binder(hold))?;
                let answer = world.answer(typed);
                labels.none_called(inside, answer.reached)?;
                let ghost = mark == Some(luminus_terms::Class::Ghost);
                // Nothing runs in a `ghost` binding (`actions.rs`).
                match ghost {
                    true => {
                        inside.runs_nothing(answer.reached)?;
                        reaching.add_reached(world, world.erased(answer.reached));
                    }
                    false => reaching.add_reached(world, answer.reached),
                }
                // A `ghost` binding is erased, and has to end; another
                // gives its name what its value holds.
                let local = match ghost {
                    true => {
                        inside.ends_here(inside.standing_where_ends(
                            &mut budget,
                            typed,
                            declared,
                        )?)?;
                        Held::default()
                    }
                    false => {
                        let (local, taken) = world.bound_held(answer.held);
                        reaching.add_reached(world, taken);
                        local
                    }
                };
                let ends = standing != Standing::Erased
                    && never_built(inside.asked, (declared, context), world).await?;
                let ends = ends && !counting.diverges();
                if ends {
                    counting.diverge();
                }
                // A value that runs a call that is no term makes its name
                // a new value, known only by its type; a sequence whose
                // type is found from its result names none, so that its
                // type names no variable bound inside it.
                let acting = world.acting(answer.reached);
                let bound = match ghost || constant {
                    true => Bound::CLOSED,
                    false => actions::binding(acting, world.depth(context)),
                };
                let evaluated = match (acting.new_value && !ghost, ending) {
                    (true, Ending::Found) => return Err(inside.refuse(Wrong::NewValueInside)),
                    (true, Ending::Checked { .. }) => None,
                    (false, _) => Some(inside.evaluate(&mut budget, context, value)?),
                };
                let level = world.depth(context);
                context = world.bind_bound(context, (declared, evaluated), local, bound);
                context = world.with_mark(context, mark);
                if constant {
                    context = world.with_closed(context);
                }
                binders.push(Binder {
                    level,
                    hold,
                    type_: declared,
                    context,
                    site: value,
                    ends,
                });
            }
            SequenceStatement::Open { value, names } => {
                let typed = ask(world.infer(inside.part(value, context, None))).await?;
                labels.none_called(inside, world.answer(typed).reached)?;
                let (local, taken) = world.bound_held(reaching.add_passing(world, typed));
                reaching.add_reached(world, taken);
                let whole = inside.evaluate(&mut budget, context, value)?;
                opened_values.push((inside.asked, world.answer(typed).type_, context));
                let acting = world.acting(world.answer(typed).reached);
                // The names a pattern opens of a path are its fields; of
                // any other value, new binders, the value taken apart.
                let start = world.depth(context);
                let path = world.flowing_path(typed);
                let flows = counting.add(world, typed);
                let value_type = world.answer(typed).type_;
                let fresh = match (path, standing) {
                    (_, Standing::Erased) => None,
                    // A record of no field has no name to carry its use:
                    // opening it uses it whole.
                    (Some(_), _) if names.is_empty() => {
                        counting.place(inside, flows, Place::Once)?;
                        None
                    }
                    (Some(path), _) => {
                        aliases.extend((0..names.len() as u32).map(|field| Alias {
                            level: start + field,
                            path: world.path_below(path, &[field]),
                        }));
                        None
                    }
                    (None, _) => {
                        counting.place(inside, flows, Place::Once)?;
                        Some(scrutinee_hold(inside.asked, (None, value_type), world).await?)
                    }
                };
                context = opened(
                    inside,
                    &mut budget,
                    (whole, world.answer(typed).type_, local),
                    names.len(),
                    (
                        matches!(ending, Ending::Checked { .. }),
                        acting.new_value,
                        actions::binding(acting, world.depth(context)),
                    ),
                )?;
                if let Some(hold) = fresh {
                    let (constructor, parameters) =
                        match record_constructor(world, inside, &mut budget, value_type)? {
                            Some((constructor, parameters)) => (Some(constructor), parameters),
                            None => (None, 0),
                        };
                    let (mut opened_binders, ended) = branch_binders(
                        inside.asked,
                        (constructor, parameters, (start, names.len(), context), hold),
                        world,
                    )
                    .await?;
                    if counting.diverges() {
                        for binder in &mut opened_binders {
                            binder.ends = false;
                        }
                    }
                    binders.extend(opened_binders);
                    if ended {
                        counting.diverge();
                    }
                }
            }
            SequenceStatement::Join {
                type_, value, ends, ..
            } => {
                let (declared, reached) = a_type(inside.asked, type_, world).await?;
                labels.none_called(inside, reached)?;
                reaching.add_reached(world, reached);
                let level = world.depth(context);
                let name = store.value(Node::Waits {
                    head: Head::Join(store.statement(StatementClosure {
                        closure: Closure {
                            source: Source::Work,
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
                let function_type = inside.weak_head(&mut budget, declared)?;
                let Node::FunctionType { closure, .. } = store.node(function_type) else {
                    return Err(inside.refuse(Wrong::Mismatch {
                        found: None,
                        expected: declared,
                    }));
                };
                let reader = inside.reader();
                let mut label_binders = Vec::new();
                let count = reader.binders(closure);
                match ends {
                    Ends::Order(order) => {
                        if order.iter().any(|&position| position as usize >= count) {
                            return Err(inside.refuse(Wrong::Malformed));
                        }
                        if !order.is_empty() {
                            constants::loop_without_key(inside, closure)?;
                        }
                        let typed =
                            ask(world.check(inside.part(value, named, Some(declared)))).await?;
                        labels.none_called(inside, world.answer(typed).reached)?;
                        reaching.add(world, typed);
                        counting.add(world, typed);
                        termination::join_ends(inside, level, order, (value, typed))?;
                        context = join_named(world, context, (declared, name), typed);
                    }
                    Ends::Unbounded => {
                        constants::loop_without_key(inside, closure)?;
                        let typed =
                            ask(world.check(inside.part(value, named, Some(declared)))).await?;
                        labels.none_called(inside, world.answer(typed).reached)?;
                        reaching.add(world, typed);
                        counting.add(world, typed);
                        reaching.add_reached(world, world.reached_may_not_end());
                        context = join_named(world, context, (declared, name), typed);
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
                                (rest, typed)
                            }
                            Ending::Found => {
                                let typed =
                                    ask(world.infer(inside.part(value, named, None))).await?;
                                (world.answer(typed).type_, typed)
                            }
                        };
                        labels.none_called(inside, world.answer(typed).reached)?;
                        held = world.held_both(held, reaching.add_passing(world, typed));
                        counting.pass(world, typed);
                        labels.label_body(
                            inside,
                            (level, count as u32),
                            world.answer(typed).reached,
                            &mut reaching,
                        )?;
                        let mut variables = Vec::with_capacity(count);
                        let marks = binders_of(world, closure);
                        context = named;
                        for index in 0..count {
                            let type_ = reader
                                .binder_type(&mut budget.work(), closure, &variables)
                                .map_err(|wrong| inside.refuse(wrong))?;
                            let level = world.depth(context);
                            let mark = marks.get(index).copied().flatten();
                            let hold = match standing {
                                Standing::Erased => Hold::Ghost,
                                _ => {
                                    hold_of(inside.asked, (type_, context, mark, standing), world)
                                        .await?
                                }
                            };
                            variables.push(store.variable(level));
                            context = world.with_mark(
                                world.bind_bound(
                                    context,
                                    (type_, None),
                                    Held::default(),
                                    Bound::PROGRAM,
                                ),
                                mark,
                            );
                            label_binders.push(Binder {
                                level,
                                hold,
                                type_,
                                context,
                                site: value,
                                ends: false,
                            });
                        }
                        binders.append(&mut label_binders);
                        let rest = reader
                            .result(&mut budget.work(), closure, &variables)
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
                let typed = ask(world.infer(inside.part(value, context, None))).await?;
                labels.none_called(inside, world.answer(typed).reached)?;
                reaching.add(world, typed);
                let value_type = world.answer(typed).type_;
                let taken_path = world.flowing_path(typed);
                let taken_flows = counting.add(world, typed);
                let taken_hold =
                    scrutinee_hold(inside.asked, (taken_path, value_type), world).await?;
                let whole = inside.evaluate(&mut budget, context, value)?;
                // The rest is a branch on a path the checker may not decide
                // (`constants.rs`).
                if standing == Standing::Runs && !constants::decided(inside, &mut budget, whole)? {
                    context = world.branching(context);
                }
                let (motive, reached) = a_type(inside.asked, type_, world).await?;
                labels.none_called(inside, reached)?;
                reaching.add_reached(world, reached);
                ending = match ending {
                    Ending::Found => Ending::Checked {
                        sequence: motive,
                        rest: motive,
                    },
                    Ending::Checked { sequence, rest } => {
                        let needed = inside.fits(&mut budget, context, motive, rest)?;
                        if let Some(holds) = needed.question() {
                            ask(holds).await?;
                        }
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
                let taken = taken_apart(inside, &mut budget, value_type)?;
                let count = taken.constructors.len() as u32;
                let own: Vec<u32> = others.iter().map(|(number, _)| number).collect();
                if constructor >= count
                    || own
                        .iter()
                        .any(|&number| number >= count || number == constructor)
                {
                    return Err(inside.refuse(Wrong::Malformed));
                }
                let numbers: Vec<u32> = if default.is_some() {
                    own.clone()
                } else {
                    (0..count).filter(|&number| number != constructor).collect()
                };
                let statement_asked = at(asked, context);
                let scrutinee = (whole, value_type);
                let reached = constructor_branches(
                    statement_asked,
                    taken.clone(),
                    numbers,
                    others,
                    (
                        scrutinee,
                        TakenUse {
                            path: taken_path,
                            hold: taken_hold,
                            flows: taken_flows.clone(),
                        },
                    ),
                    Motive::Constant(motive),
                    world,
                )
                .await?;
                let (reached, other, mut others_counted) = reached;
                labels.none_called(inside, reached)?;
                reaching.add_reached(world, reached);
                held = world.held_both(held, other);
                if let Some(default) = default {
                    let mut excluded = own;
                    let place = excluded.partition_point(|&number| number < constructor);
                    excluded.insert(place, constructor);
                    let reached = default_branch(
                        statement_asked,
                        taken.clone(),
                        excluded,
                        default,
                        (scrutinee, (taken_path, taken_flows.clone())),
                        Motive::Constant(motive),
                        world,
                    )
                    .await?;
                    let (reached, other, counted) = reached;
                    labels.none_called(inside, reached)?;
                    reaching.add_reached(world, reached);
                    held = world.held_both(held, other);
                    others_counted = Some(match others_counted {
                        Some(mut joined) => {
                            joined.join(world, counted);
                            joined
                        }
                        None => counted,
                    });
                }
                let Entry::Fits(entered) =
                    enter(inside, &mut budget, &taken, constructor, scrutinee)?
                else {
                    return Err(inside.refuse(Wrong::NeverFits));
                };
                if names.len() != entered.fields + stated.len() {
                    return Err(inside.refuse(Wrong::Hypothesis));
                }
                let fields = entered.fields;
                let (entered, reached) =
                    hypotheses(statement_asked, entered, stated, world).await?;
                let start = world.depth(context);
                labels.none_called(inside, reached)?;
                reaching.add_reached(world, reached);
                // The rest of the sequence is the branch of the
                // constructor: a frame of its own.
                let (fields_bound, ended) = branch_binders(
                    statement_asked,
                    (
                        taken.constructors.get(constructor as usize).copied(),
                        taken.parameters,
                        (start, fields, entered),
                        taken_hold,
                    ),
                    world,
                )
                .await?;
                frames.push(Frame {
                    outer: std::mem::take(&mut counting),
                    binders: std::mem::replace(&mut binders, fields_bound),
                    aliases: std::mem::take(&mut aliases),
                    through: through.take(),
                    others: others_counted,
                    looks: (statement_asked, taken.clone(), taken_hold, taken_path),
                });
                if ended {
                    counting.diverge();
                }
                through = Some((
                    taken_path,
                    (start..start + fields as u32).collect(),
                    taken_flows,
                ));
                context = entered;
            }
        }
        before += statement.slots();
        cursor = next.word();
    }
    let (type_, typed, type_context) = match ending {
        Ending::Found => {
            let typed = ask(world.infer(here.part(result, context, None))).await?;
            (world.answer(typed).type_, typed, context)
        }
        Ending::Checked { sequence, rest } => {
            let typed = ask(world.check(here.part(result, context, Some(rest)))).await?;
            (sequence, typed, asked.context)
        }
    };
    let inside = Here::new(world, at(asked, context));
    labels.none_called(inside, world.answer(typed).reached)?;
    for (at, whole, opened_context) in opened_values {
        let reading = Reading {
            whole,
            context: opened_context,
            read: type_,
            read_context: type_context,
            taken_apart: true,
        };
        ask(world.reads_proof(at, reading)).await?;
    }
    held = world.held_both(held, reaching.add_passing(world, typed));
    let uses = match standing {
        // Where nothing is counted, the sequence only mentions.
        Standing::Erased => {
            counting.add(world, typed);
            for frame in frames.drain(..).rev() {
                counting.add_uses(world, frame.outer.uses(world));
                if let Some(others) = frame.others {
                    counting.add_uses(world, others.uses(world));
                }
            }
            counting.mentioned(world.depth(asked.context)).uses(world)
        }
        _ => {
            counting.pass(world, typed);
            loop {
                if let Some((path, fields, taken)) = through.take() {
                    if let Some(path) = path {
                        counting.through(world, path, &fields);
                    }
                    counting.place(here, taken, Place::Once)?;
                }
                counting.alias(world, &aliases);
                counting =
                    close(here.asked, (counting, std::mem::take(&mut binders)), world).await?;
                let Some(frame) = frames.pop() else {
                    break;
                };
                if let Some(others) = frame.others {
                    counting.join(world, others);
                }
                let (statement_asked, taken, taken_hold, taken_path) = frame.looks;
                let looks = looks_at(
                    statement_asked,
                    (taken, taken_hold, taken_path, counting.clone()),
                    world,
                )
                .await?;
                let rest = std::mem::replace(&mut counting, frame.outer);
                let flows = counting.add_uses(world, rest.uses(world));
                counting.flow(flows);
                let flows = counting.add_uses(world, looks);
                counting.flow(flows);
                binders = frame.binders;
                aliases = frame.aliases;
                through = frame.through;
            }
            counting.uses(world)
        }
    };
    Ok(here.typed_counted(type_, labels.closed(world, reaching), held, uses))
}

/// What a statement that takes a value apart leaves to the end of the
/// sequence: what was counted before it, the binders and aliases that
/// close around its rest, and what its other branches used.
#[derive(Clone, Debug)]
struct Frame {
    outer: Counting,
    binders: Vec<Binder>,
    aliases: Vec<Alias>,
    through: Option<Through>,
    others: Option<Counting>,
    /// The statement, the type it takes apart and how it holds the
    /// value, which say what it looks at (`matches::looks_at`).
    looks: (Asked, TakenApart, Hold, Option<Path>),
}

/// The rest of a statement that takes a value apart: the path taken
/// apart, where it is one, the fields bound, and what flows out of the
/// value, taken apart there.
type Through = (Option<Path>, Vec<u32>, Vec<crate::features::uses::Flow>);

/// The constructor of the record `type_` is, where it is one.
fn record_constructor(
    world: &World<'_>,
    here: Here<'_, '_>,
    budget: &mut Budget,
    type_: Value,
) -> Result<Option<(Global, usize)>, Refusal> {
    let head = here.read_type(budget, type_)?;
    let Node::Rigid { global, .. } = world.store.node(head) else {
        return Ok(None);
    };
    let block = world.source(global.source);
    let (Some(luminus_terms::Declaration::Former { parameters, .. }), [member]) = (
        block.declaration(global.member),
        block.constructors(global.member),
    ) else {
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

/// The value of `term`, a type, read where `here` stands, and what it
/// reached.
#[rule]
fn a_type<'b>(asked: Asked, term: Term, world: &World<'b>) -> Result<(Value, Reached), Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let typed = ask(world.infer(here.erased(term, here.asked.context))).await?;
    here.type_level(&mut budget, typed)?;
    let value = here.evaluate(&mut budget, here.asked.context, term)?;
    Ok((value, world.answer(typed).reached))
}

/// The context after a statement that opens `whole`, of `type_`, into
/// `names` fields. `refines` says whether a variable opened is the
/// constructor of new variables, or each name the projection of it.
fn opened(
    here: Here<'_, '_>,
    budget: &mut Budget,
    (whole, type_, held): (Value, Value, Held),
    names: usize,
    (refines, opaque, bound): (bool, bool, Bound),
) -> Result<Context, Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = here.reader();
    let refuse = |wrong| here.refuse(wrong);
    // An `Equal` is taken apart as what it stands for.
    let head = here.read_type(budget, type_)?;
    // The binders of the fields, the values read before the first, and
    // the value of a constructor applied to the fields.
    let (closure, parameters, constructor) = match store.node(head) {
        Node::TupleType(closure) => (closure, Vec::new(), None),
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
            if reader.declared_binders(constructor) == Some(0) {
                return match names {
                    0 => Ok(here.asked.context),
                    _ => Err(refuse(Wrong::Malformed)),
                };
            }
            let (closure, parameters) = record_binders(here, budget, global, instance, arguments)?;
            (closure, parameters, Some((constructor, instance)))
        }
        _ => return Err(refuse(Wrong::Malformed)),
    };
    if reader.binders(closure) != parameters.len() + names {
        return Err(refuse(Wrong::Malformed));
    }
    let variable = match store.node(here.weak_head(budget, whole)?) {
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
        let field_type = reader
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(refuse)?;
        let field_held = world.field_held(held, field).0;
        let value = match fresh {
            true => store.variable(world.depth(context)),
            false => reader
                .project(&mut budget.work(), whole, field)
                .map_err(refuse)?,
        };
        let given = (!fresh).then_some(value);
        context = world.bind_bound(context, (field_type, given), field_held, bound);
        values.push(value);
    }
    let Some(level) = variable else {
        return Ok(context);
    };
    let constructed = match constructor {
        None => store.value(Node::Tuple(store.values(&values[first..]))),
        Some((global, instance)) => store.value(Node::Rigid {
            global,
            instance,
            arguments: store.values(&values),
        }),
    };
    let refinements = store.refine(world.refinements(context), level, constructed);
    Ok(world.refine(context, refinements))
}

/// The context with the name of a join point bound, whose function is
/// `typed`: a call of it runs what its function mentions
/// (`actions.rs`).
fn join_named(
    world: &World<'_>,
    context: Context,
    (type_, name): (Value, Value),
    typed: Typed,
) -> Context {
    let bound = Bound {
        holds: world.acting(world.answer(typed).reached).acts,
        program: false,
    };
    world.bind_bound(context, (type_, Some(name)), Held::default(), bound)
}

/// The type of a join point's name where `term` is one, read in
/// `context`: a variable whose value is a join point. Its name stands only
/// as the function of a call, which asks this in place of its type.
pub(crate) fn join_point(world: &World<'_>, context: Context, term: Term) -> Option<Value> {
    let Form::Variable(index) = world.block.form(term) else {
        return None;
    };
    let value = world.store.lookup(world.environment(context), index)?;
    match world.store.node(value) {
        Node::Waits {
            head: Head::Join(_),
            spine: Spine::NONE,
        } => world.type_of(context, index),
        _ => None,
    }
}
