//! Taking a value apart (`language/syntax.md`, `match`, Patterns in a
//! binding), which a `match` and a statement of a sequence both do, and a
//! record into its fields, which a projection, a statement that opens a
//! record and the count of uses read (`record_binders`).
//!
//! The scrutinee's type is a `type` applied (`taken_apart`). The motive
//! is a type under one variable of that type (`Motive`), or one type, that
//! of a statement. For each constructor, the indices of the scrutinee's type
//! are unified with those the constructor gives over new variables for
//! its fields (`unify.rs`), then, where none is left, the scrutinee with
//! the constructor. A constructor with no unifier needs no branch; a
//! branch it has is checked with nothing refined, under the equations it
//! began with, which contradict. A constructor that fits needs a branch,
//! checked with what the unification solved in force (its refinements,
//! in the context), and its hypotheses, an `Equal` of each equation left
//! whose two sides have one type, against the motive at the constructor,
//! or at the scrutinee where an equation of the indices is left.
//!
//! The default branch is that of every constructor with none of its own.
//! It refines nothing and is checked against the motive at the scrutinee;
//! its hypotheses, where it states them, say that the scrutinee is no
//! value of each constructor with a branch of its own.
//!
//! Time: one unification for each constructor with a branch, and for
//! each constructor where there is no default, beside the parts. Space:
//! the fields and the equations of one constructor at a time.

use luminus_rules::{Array, FrozenArray, InRun, Refusal, ask, indices, region, require, waits};
use luminus_terms::Term;
use luminus_terms::{Branch, Branches, Declaration, Form, Known, MemoryFormer, Terms};

use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::features::answers::{Event, Fields, Holding, Parts, Stands, event, place};
use crate::features::{Here, never_built};
use crate::unify::{Equation, Unifying};
use crate::values::{
    Closure, Environment, Global, Head, Instance, Node, Value, Values as ValueList,
};
use crate::waiting::caught;
use crate::world::{Asked, Context, Missing, Variable, Wrong};

/// The `type` applied that a scrutinee is of.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) struct TakenApart {
    former: Global,
    instance: Instance,
    /// The arguments of the type: its parameters, then its indices.
    arguments: ValueList,
    pub(crate) parameters: usize,
    /// Whether the type is a quotient, whose one constructor is its
    /// class.
    pub(crate) quotient: bool,
    /// What each field a branch binds is to the analyses: what the
    /// scrutinee is.
    pub(crate) fields: Variable,
}

impl TakenApart {
    /// The arguments of the type: its parameters, then its indices.
    fn arguments<'w>(&self, world: &'w World<'_>) -> &'w [Value] {
        world.store.list(self.arguments)
    }

    /// How many constructors the type has.
    /// The former of the type, at its instance.
    pub(crate) fn former(&self) -> (Global, Instance) {
        (self.former, self.instance)
    }

    pub(crate) fn constructor_count(&self, world: &World<'_>) -> usize {
        world
            .source(self.former.source)
            .constructors(self.former.member)
            .len()
    }

    /// The constructor `number` of the type, where it has one.
    pub(crate) fn constructor(&self, world: &World<'_>, number: u32) -> Option<Global> {
        let member = *world
            .source(self.former.source)
            .constructors(self.former.member)
            .get(number as usize)?;
        Some(Global {
            source: self.former.source,
            member,
        })
    }
}

/// A constructor of the type of a scrutinee over new variables for its
/// fields.
#[derive(Clone, Debug)]
struct Constructed {
    value: Value,
    /// The type the constructor gives at those variables.
    type_: Value,
    /// The type of each field, under the fields before it.
    fields: Vec<Value>,
    /// The context of the `match` with the fields bound.
    context: Context,
}

/// What the branch of a constructor is checked with.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entered {
    /// The fields bound, and what the unification solved in force.
    context: Context,
    pub(crate) fields: usize,
    /// One hypothesis for each, in order.
    equations: Array<Equation>,
    /// The value the motive is read at.
    at: Value,
}

/// What a constructor is to a `match`.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Entry {
    /// No value of it is at the type of the scrutinee.
    Omitted(Entered),
    Fits(Entered),
}

/// What the branches of a `match` are checked against, at the value of
/// each: its motive, a type under one name; or one type, that of a
/// statement of a sequence that takes a value apart.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Motive {
    Over(luminus_terms::Term),
    Constant(Value),
}

/// The branches of the constructors `numbers` of the type taken apart,
/// each read under `asked`'s context, each placed into a copy of
/// `parent`, a branch of the rule: a constructor that fits needs a branch, and one that has a
/// branch is checked with what its unification left, against the
/// motive. What they placed, met; none where there is none.
#[waits]
#[allow(clippy::too_many_arguments)]
pub(crate) fn constructor_branches<'w, 'b>(
    asked: Asked,
    parent: Parts,
    taken: TakenApart,
    numbers: Array<u32>,
    branches: Branches<'b>,
    scrutinee: (Value, Value),
    motive: Motive,
    world: &'w World<'b>,
) -> Result<Option<Parts>, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let mut joined: Option<Parts> = None;
    let start = world.depth(asked.context);
    for at in indices(0..numbers.len()) {
        let number = numbers.read(world)[at];
        let branch = branches.get(number);
        let entry = enter(here, taken, number, scrutinee).await?;
        let (entered, branch, fits) = match (entry, branch) {
            (Entry::Omitted(_), None) => continue,
            (Entry::Fits(_), None) => return Err(here.refuse(Wrong::MissingBranch)),
            (Entry::Omitted(entered), Some(branch)) => (entered, branch, false),
            (Entry::Fits(entered), Some(branch)) => (entered, branch, true),
        };
        let form = world.source(here.asked.source).branch_form(branch);
        if form.fields() != entered.fields {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        let (context, mut parts) =
            hypotheses(asked, (parent, entered, form.hypotheses), world).await?;
        let at = entered.at;
        let expected = motive_at(here, motive, at).await?;
        let typed = {
            let part_question = world.check(here.part(form.body, context, Some(expected)));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        parts = place(asked, (parts, typed, Stands::Value), world).await?;
        // The scrutinee is taken apart, once, where a branch of a
        // constructor is taken.
        let fields = entered.fields as u32;
        parts = event(asked, (parts, Event::Through(Some((start, fields)))), world).await?;
        let bound = Fields {
            constructor: taken.constructor(world, number),
            parameters: taken.parameters,
            start,
            count: entered.fields,
            context,
            holding: Holding::Taken,
            fresh: true,
            reached: fits,
        };
        parts = event(asked, (parts, Event::Fields(bound)), world).await?;
        parts = event(asked, (parts, Event::Close), world).await?;
        joined = Some(match joined {
            Some(joined) => joined.join(world, parts),
            None => parts,
        });
    }
    Ok(joined)
}

/// The hypotheses of the branch of a constructor, each the `Equal` of an
/// equation its unification left, in order, placed into `parts`: the
/// context of the branch with them bound.
#[waits]
pub(crate) fn hypotheses<'w, 'b>(
    asked: Asked,
    (mut parts, entered, stated): (Parts, Entered, Terms<'b>),
    world: &'w World<'b>,
) -> Result<(Context, Parts), Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    if stated.len() != entered.equations.len() {
        return Err(here.refuse(Wrong::Hypothesis));
    }
    let mut context = entered.context;
    for position in indices(0..entered.equations.len()) {
        let equation = entered.equations.read(world)[position];
        let type_term = stated.get(position);
        let typed = {
            let part_question = world.infer(here.part(type_term, context, None));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let (type_, states) =
            hypothesis_states(here, type_type, (context, type_term), equation).await?;
        if !states {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        context = world.bind(context, type_, None);
    }
    Ok((context, parts))
}

/// The type of a hypothesis, written `type_term` in `context`, its type
/// `type_type` checked to be a type, and whether it states `equation`.
#[waits]
fn hypothesis_states<'w, 'b>(
    here: Here<'w, 'b>,
    type_type: Value,
    (context, type_term): (Context, Term),
    equation: Equation,
) -> Result<(Value, bool), Refusal> {
    here.sort_level(type_type)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let type_ = in_context(here, context)
        .evaluate(context, type_term)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    Ok((
        type_,
        states_equation(here, context, type_, equation).await?,
    ))
}

/// The type of a hypothesis, written `type_term` in `context`, its type
/// `type_type` checked to be a type, and whether it says the scrutinee is
/// no value of the constructor `number` of `taken`.
#[waits]
fn hypothesis_excludes<'w, 'b>(
    here: Here<'w, 'b>,
    (type_type, context, type_term): (Value, Context, Term),
    (taken, number): (TakenApart, u32),
    scrutinee: (Value, Value),
) -> Result<(Value, bool), Refusal> {
    here.sort_level(type_type)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let stated = here
        .evaluate(context, type_term)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let excludes = states_exclusion(here, context, stated, taken, number, scrutinee).await?;
    Ok((stated, excludes))
}

/// The default branch, of every constructor not in `own`, placed into
/// `parent`, a branch of the rule: it refines nothing, and its hypotheses, where it
/// states them, say that the scrutinee is no value of each constructor
/// of `own`.
#[waits]
pub(crate) fn default_branch<'w, 'b>(
    asked: Asked,
    (parent, taken): (Parts, TakenApart),
    own: Array<u32>,
    default: Branch,
    (scrutinee_value, scrutinee_type): (Value, Value),
    motive: Motive,
    world: &'w World<'b>,
) -> Result<Parts, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let mut parts = parent;
    let form = world.source(here.asked.source).branch_form(default);
    if form.fields() != 0 || !(form.hypotheses.is_empty() || form.hypotheses.len() == own.len()) {
        return Err(here.refuse(Wrong::Hypothesis));
    }
    let mut context = asked.context;
    for position in indices(0..own.len().min(form.hypotheses.len())) {
        let number = own.read(world)[position];
        let type_term = form.hypotheses.get(position);
        let typed = {
            let part_question = world.infer(here.part(type_term, context, None));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let (stated, excludes) = hypothesis_excludes(
            here,
            (type_type, context, type_term),
            (taken, number),
            (scrutinee_value, scrutinee_type),
        )
        .await?;
        if !excludes {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        context = world.bind(context, stated, None);
    }
    let expected = motive_at(here, motive, scrutinee_value).await?;
    let typed = {
        let part_question = world.check(here.part(form.body, context, Some(expected)));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    parts = place(asked, (parts, typed, Stands::Value), world).await?;
    parts = event(asked, (parts, Event::Through(None)), world).await?;
    let bound = Fields {
        constructor: None,
        parameters: 0,
        start: world.depth(asked.context),
        count: 0,
        context,
        holding: Holding::Ghost,
        fresh: true,
        reached: true,
    };
    parts = event(asked, (parts, Event::Fields(bound)), world).await?;
    event(asked, (parts, Event::Close), world).await
}

/// The question of this rule, read in `context`: its reader holds the
/// refinements of that context.
fn in_context<'w, 'b, R: Copy>(here: Here<'w, 'b, R>, context: Context) -> Here<'w, 'b, R> {
    Here {
        asked: here.part(here.asked.term, context, None),
        ..here
    }
}

/// The motive at `value`: its body under the context of the `match` and
/// the value.
#[waits]
pub(crate) fn motive_at<'w, 'b>(
    here: Here<'w, 'b>,
    motive: Motive,
    value: Value,
) -> Result<Value, Refusal> {
    let motive = match motive {
        Motive::Over(motive) => motive,
        Motive::Constant(type_) => return Ok(type_),
    };
    let world = here.world;
    let environment = world
        .store
        .push(world.environment(here.asked.context), value);
    here.reader()
        .evaluate(here.asked.source, Instance::OWN, environment, motive)
        .await
        .map_err(|wrong| here.refuse(wrong))
}

/// The `type` applied a value of `type_` is taken apart by. A type of
/// another head has no constructors to look at.
#[waits]
pub(crate) fn taken_apart<'w, 'b>(here: Here<'w, 'b>, type_: Value) -> Result<TakenApart, Refusal> {
    taken_apart_in(here.reader(), type_)
        .await
        .map_err(|wrong| here.refuse(wrong))
}

/// `taken_apart`, read by `reader`: what it refuses is said, not placed.
#[waits]
fn taken_apart_in<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<TakenApart, Wrong> {
    let world = reader.world;
    let type_ = reader.weak_head(type_).await?;
    let (former, instance, arguments) = match world.store.node(type_) {
        Node::Rigid {
            global,
            instance,
            arguments,
        } => (global, instance, arguments),
        Node::Waits {
            head: Head::Global(global, _),
            ..
        } if matches!(
            world.source(global.source).known(global.member),
            Some(Known::Former {
                memory: Some(MemoryFormer::Pointer),
                ..
            })
        ) =>
        {
            return Err(Wrong::Missing(Missing::AddressMatched));
        }
        _ => return Err(Wrong::NotInductive),
    };
    let Some((Declaration::Former { parameters, .. }, _)) = reader.declaration(former).await?
    else {
        return Err(Wrong::NotInductive);
    };
    let block = world.source(former.source);
    let quotient = matches!(block.known(former.member), Some(Known::Quotient { .. }));
    if world.store.list(arguments).len() < parameters as usize {
        return Err(Wrong::Malformed);
    }
    Ok(TakenApart {
        former,
        instance,
        arguments,
        parameters: parameters as usize,
        quotient,
        fields: Variable::CLOSED,
    })
}

/// The closure of the declared type of a member of the type taken
/// apart, where it is a function type.
#[waits]
fn declared_closure<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    taken: TakenApart,
    global: Global,
) -> Result<Option<Closure>, Refusal> {
    declared_closure_in(here.reader(), taken, global)
        .await
        .map_err(|wrong| here.refuse(wrong))
}

/// `declared_closure`, read by `reader`: what it refuses is said, not placed.
#[waits]
fn declared_closure_in<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    taken: TakenApart,
    global: Global,
) -> Result<Option<Closure>, Wrong> {
    let (declaration, source) = reader
        .declaration_whole(global)
        .await?
        .ok_or(Wrong::Malformed)?;
    let declared = reader
        .evaluate(
            source,
            taken.instance,
            Environment::EMPTY,
            declaration.type_(),
        )
        .await?;
    let declared = reader.weak_head(declared).await?;
    Ok(match reader.world.store.node(declared) {
        Node::FunctionType { closure, .. } => Some(closure),
        _ => None,
    })
}

/// The constructor `number` of the type taken apart, at its parameters,
/// over new variables for its fields bound in `context`.
#[waits]
fn constructed<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    taken: TakenApart,
    number: u32,
    context: Context,
) -> Result<Constructed, Refusal> {
    constructed_in(here.reader(), taken, number, context)
        .await
        .map_err(|wrong| here.refuse(wrong))
}

/// `constructed`, read by `reader`: what it refuses is said, not placed.
#[waits]
fn constructed_in<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    taken: TakenApart,
    number: u32,
    context: Context,
) -> Result<Constructed, Wrong> {
    let world = reader.world;
    let store = &world.store;
    let constructor = taken
        .constructor(world, number)
        .expect("a constructor of the type");
    let mut arguments = FrozenArray::of(reader, &taken.arguments(world)[..taken.parameters]);
    let mut fields = FrozenArray::new();
    let mut context = context;
    let type_ = match declared_closure_in(reader, taken, constructor).await? {
        Some(closure) => {
            let count = reader.binders(closure);
            if count < taken.parameters {
                return Err(Wrong::Malformed);
            }
            for _ in taken.parameters..count {
                let field_type = reader.binder_type(closure, arguments.read()).await?;
                arguments = arguments.push(reader, store.variable(world.depth(context)));
                fields = fields.push(reader, field_type);
                context = world.bind_variable(context, (field_type, None), taken.fields);
            }
            reader.result(closure, arguments.read()).await?
        }
        None if taken.parameters == 0 => {
            let (declaration, source) = reader
                .declaration_whole(constructor)
                .await?
                .ok_or(Wrong::Malformed)?;
            reader
                .evaluate(
                    source,
                    taken.instance,
                    Environment::EMPTY,
                    declaration.type_(),
                )
                .await?
        }
        None => return Err(Wrong::Malformed),
    };
    let value = reader
        .constructed(constructor, taken.instance, arguments.read())
        .await?;
    let fields = fields.to_vec();
    Ok(Constructed {
        value,
        type_,
        fields,
        context,
    })
}

/// The indices of the type taken apart against those of `other`, a type
/// a constructor gives: each at the type its binder has under the
/// arguments before it, on its own side.
#[waits]
fn index_equations<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    taken: TakenApart,
    other: Value,
) -> Result<Vec<Equation>, Refusal> {
    index_equations_in(here.reader(), taken, other)
        .await
        .map_err(|wrong| here.refuse(wrong))
}

/// `index_equations`, read by `reader`: what it refuses is said, not placed.
#[waits]
fn index_equations_in<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    taken: TakenApart,
    other: Value,
) -> Result<Vec<Equation>, Wrong> {
    let world = reader.world;
    if taken.arguments(world).len() == taken.parameters {
        return Ok(Vec::new());
    }
    let other = reader.weak_head(other).await?;
    let Node::Rigid {
        global, arguments, ..
    } = world.store.node(other)
    else {
        return Err(Wrong::Malformed);
    };
    let other = world.store.list(arguments);
    if global != taken.former || other.len() != taken.arguments(world).len() {
        return Err(Wrong::Malformed);
    }
    let Some(closure) = declared_closure_in(reader, taken, taken.former).await? else {
        return Err(Wrong::Malformed);
    };
    let mut equations: &[Equation] = &[];
    for position in taken.parameters..other.len() {
        let left_type = reader
            .binder_type(closure, &taken.arguments(world)[..position])
            .await?;
        let right_type = reader.binder_type(closure, &other[..position]).await?;
        equations = reader.with(
            equations,
            Equation {
                left: taken.arguments(world)[position],
                right: other[position],
                left_type,
                right_type,
            },
        );
    }
    Ok(equations.to_vec())
}

/// Whether the constructor `number` fits the type of the scrutinee, and
/// what its branch is checked with.
#[waits]
pub(crate) fn enter<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    taken: TakenApart,
    number: u32,
    (scrutinee, scrutinee_type): (Value, Value),
) -> Result<Entry, Refusal> {
    enter_in(here.reader(), taken, number, (scrutinee, scrutinee_type))
        .await
        .map_err(|wrong| here.refuse(wrong))
}

/// `enter`, read by `reader`: what it refuses is said, not placed.
#[waits]
fn enter_in<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    taken: TakenApart,
    number: u32,
    (scrutinee, scrutinee_type): (Value, Value),
) -> Result<Entry, Wrong> {
    let (value, type_, fields, inner) = constructed_in(reader, taken, number, reader.context)
        .await
        .map(|constructed| {
            (
                constructed.value,
                constructed.type_,
                constructed.fields.len(),
                constructed.context,
            )
        })?;
    let indices = reader.freeze(&index_equations_in(reader, taken, type_).await?);
    let whole = Equation {
        left: scrutinee,
        right: value,
        left_type: scrutinee_type,
        right_type: type_,
    };
    let unifying = Unifying::new(reader, inner);
    let fitted = match unifying.unify(indices).await? {
        Some((unifying, left)) if left.is_empty() => unifying
            .unify(unifying.freeze(&[whole]))
            .await?
            .map(|(unifying, after)| (unifying, after, value)),
        Some((unifying, left)) => Some((unifying, left, scrutinee)),
        None => None,
    };
    let Some((unifying, left, at)) = fitted else {
        // No value of the constructor is at the type: its branch is
        // checked under the equations it began with, nothing solved.
        let began = reader.with(indices, whole);
        let unifying = Unifying::new(reader, inner);
        return Ok(Entry::Omitted(Entered {
            context: inner,
            fields,
            equations: Array::of(one_typed(unifying, began).await?, reader.world),
            at: scrutinee,
        }));
    };
    let context = reader.world.refine(inner, unifying.refinements());
    Ok(Entry::Fits(Entered {
        context,
        fields,
        equations: Array::of(one_typed(unifying, left).await?, reader.world),
        at,
    }))
}

/// What the branch of a constructor of the type of a scrutinee is
/// checked with, as the elaborator writes it: the language's rule
/// (`enter`), read once, here.
#[derive(Clone, Copy, Debug)]
pub struct Branching {
    /// Whether a value of the constructor is at the type of the scrutinee:
    /// a branch where none is is no code.
    pub fits: bool,
    /// The fields bound, and what the unification solved in force.
    pub context: Context,
    pub fields: u32,
    /// How many hypotheses the branch states, after its fields.
    pub hypotheses: u32,
    /// The equation each hypothesis states, in order, read in `context`
    /// with the hypotheses before it bound: its type, its left side and
    /// its right side, three values each.
    pub equations: ValueList,
}

/// The `type` a value is taken apart by.
#[derive(Clone, Copy, Debug)]
pub struct Former {
    pub former: Global,
    pub parameters: u32,
    pub constructors: u32,
    /// Whether the type has indices.
    pub indexed: bool,
    /// Whether it is a quotient, whose one constructor is its class.
    pub quotient: bool,
}

/// The `type` a value of `type_` is taken apart by, read where `at`
/// stands. A type of another head has no constructors to look at.
#[waits]
pub fn taken_former<'w, 'b>(
    at: Asked,
    type_: Value,
    world: &'w World<'b>,
) -> Result<Former, Refusal> {
    let here = Here::new(world, at).in_run(region().await);
    let taken = taken_apart(here, type_).await?;
    Ok(Former {
        former: taken.former,
        parameters: taken.parameters as u32,
        constructors: taken.constructor_count(world) as u32,
        indexed: taken.arguments(world).len() > taken.parameters,
        quotient: taken.quotient,
    })
}

/// What the branch of the constructor `number` is checked with in a
/// `match` whose scrutinee is `at`'s term, of the type `type_`, where `at`
/// stands.
#[waits]
pub fn branching<'w, 'b>(
    at: Asked,
    (type_, number): (Value, u32),
    world: &'w World<'b>,
) -> Result<Branching, Refusal> {
    let here = Here::new(world, at).in_run(region().await);
    let taken = taken_apart(here, type_).await?;
    if number as usize >= taken.constructor_count(world) {
        return Err(here.refuse(Wrong::Malformed));
    }
    let scrutinee = here
        .evaluate(at.context, at.term)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let (fits, entered) = match enter(here, taken, number, (scrutinee, type_)).await? {
        Entry::Omitted(entered) => (false, entered),
        Entry::Fits(entered) => (true, entered),
    };
    Ok(Branching {
        fits,
        context: entered.context,
        fields: entered.fields as u32,
        hypotheses: entered.equations.len() as u32,
        equations: stated(world, entered.equations.read(world)),
    })
}

/// A `match` on `scrutinee` read by `reader` in its context, as the
/// language's rule checks it (`enter`): the type of the scrutinee, and
/// what the branch of each constructor is checked with, by number. None
/// where the type of the scrutinee is not known there, or is no `type`
/// taken apart. What writes a `match` from a value reads it so, since its
/// branches state the equations its scrutinee leaves, and a scrutinee
/// written in another shape than it was checked in leaves others.
#[waits]
pub fn branchings<'w, 'b>(
    reader: Reader<'w, 'b>,
    scrutinee: Value,
) -> Result<Option<(Value, &'w [Branching])>, Wrong> {
    let Some(type_) = caught(reader.type_of(scrutinee).await)?.ok().flatten() else {
        return Ok(None);
    };
    let Ok(taken) = caught(taken_apart_in(reader, type_).await)? else {
        return Ok(None);
    };
    let mut found: &[Branching] = &[];
    for number in 0..taken.constructor_count(reader.world) as u32 {
        let (fits, entered) = match enter_in(reader, taken, number, (scrutinee, type_)).await? {
            Entry::Omitted(entered) => (false, entered),
            Entry::Fits(entered) => (true, entered),
        };
        let branching = Branching {
            fits,
            context: entered.context,
            fields: entered.fields as u32,
            hypotheses: entered.equations.len() as u32,
            equations: stated(reader.world, entered.equations.read(reader.world)),
        };
        found = reader.with(found, branching);
    }
    Ok(Some((type_, found)))
}

/// The type and the two sides of each of `equations`, in order.
fn stated(world: &World<'_>, equations: &[Equation]) -> ValueList {
    let sides: Vec<Value> = equations
        .iter()
        .flat_map(|equation| [equation.left_type, equation.left, equation.right])
        .collect();
    world.store.values(&sides)
}

/// The equations that are hypotheses: those whose two sides have one
/// type.
#[waits]
fn one_typed<'w, 'b>(
    unifying: Unifying<'w, 'b>,
    equations: &'w [Equation],
) -> Result<Vec<Equation>, Wrong> {
    let mut kept: &[Equation] = &[];
    for &equation in equations {
        if unifying
            .same(equation.left_type, equation.right_type)
            .await?
        {
            kept = unifying.with(kept, equation);
        }
    }
    Ok(kept.to_vec())
}

/// Whether `left` and `right` are one, read in `context` at `depth`,
/// their levels aside: what a branch states is at every level.
#[waits]
fn same<'w, 'b>(
    here: Here<'w, 'b>,
    context: Context,
    depth: u32,
    (left, right): (Value, Value),
) -> Result<bool, Wrong> {
    (here.reader_in(context))
        .compare(depth, left, right, Comparison::Same)
        .await
}

/// The type, the left and the right side of an `Equal`, where `value`
/// is one: the former the library names `Equal` applied.
#[waits]
fn equality<'w, 'b>(
    here: Here<'w, 'b>,
    context: Context,
    value: Value,
) -> Result<Option<[Value; 3]>, Refusal> {
    let world = here.world;
    let value = in_context(here, context)
        .weak_head(value)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::Rigid {
        global, arguments, ..
    } = world.store.node(value)
    else {
        return Ok(None);
    };
    if !matches!(
        world.source(global.source).known(global.member),
        Some(Known::Equal { .. })
    ) {
        return Ok(None);
    }
    Ok(match *world.store.list(arguments) {
        [type_, left, right] => Some([type_, left, right]),
        _ => None,
    })
}

/// Whether `stated`, read in `context`, is an `Equal`; where it is, its
/// type, its left side and its right side are required to be the
/// equation's, levels aside: an equality is at every level. A side the
/// elaborator wrote as a hole is so decided.
#[waits]
pub(crate) fn states_equation<'w, 'b>(
    here: Here<'w, 'b>,
    context: Context,
    stated: Value,
    equation: Equation,
) -> Result<bool, Refusal> {
    let Some(sides) = equality(here, context, stated).await? else {
        return Ok(false);
    };
    let own = [equation.left_type, equation.left, equation.right];
    for at in 0..3 {
        states(here, context, (sides[at], own[at])).await;
    }
    Ok(true)
}

/// Requires that `stated`, a part of what a branch states, read in
/// `context`, is `own`, levels aside.
#[waits]
fn states<'w, 'b>(here: Here<'w, 'b>, context: Context, (stated, own): (Value, Value)) {
    let asked = in_context(here, context).asked;
    require(here.world.states(asked, (context, stated, own)), ()).await;
}

/// Whether `stated`, read in `context`, has the shape of what says that
/// the scrutinee is no value of the constructor `number`: `function
/// (fields, Equal(scrutinee, .C(fields))) -> Empty`; of a `type` with an
/// index, the `Equal` of the tuples of the indices and the value, at the
/// tuple type of the indices and of the type at them. Where it has, each
/// field's type, and the type and sides of the `Equal`, are required to be
/// those, levels aside (`states`).
#[waits]
fn states_exclusion<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    context: Context,
    stated: Value,
    taken: TakenApart,
    number: u32,
    (scrutinee, scrutinee_type): (Value, Value),
) -> Result<bool, Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = in_context(here, context).reader();
    let refuse = move |wrong| here.refuse(wrong);
    let stated = here
        .weak_head(stated)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::FunctionType { closure, .. } = store.node(stated) else {
        return Ok(false);
    };
    // The binders of the stated type and the fields of the constructor
    // are one run of variables, from the depth of the context.
    let (value, constructed_type, field_types) = constructed(here, taken, number, context)
        .await
        .map(|constructed| {
            (
                constructed.value,
                constructed.type_,
                here.freeze(&constructed.fields),
            )
        })?;
    let fields = field_types.len();
    if reader.binders(closure) != fields + 1 {
        return Ok(false);
    }
    let depth = world.depth(context);
    let variables =
        here.freeze_each((0..=fields as u32).map(|index| store.variable(depth + index)));
    // Each binder's type is read under the binders before it.
    let mut under = context;
    for index in 0..field_types.len() {
        let binder = reader
            .binder_type(closure, &variables[..index])
            .await
            .map_err(refuse)?;
        states(here, under, (binder, field_types[index])).await;
        under = world.bind(under, field_types[index], None);
    }
    let equation = reader
        .binder_type(closure, &variables[..fields])
        .await
        .map_err(refuse)?;
    let result = reader.result(closure, variables).await.map_err(refuse)?;
    let inside = world.bind(under, equation, None);
    let result = here
        .weak_head(result)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let empty = match store.node(result) {
        Node::Rigid {
            global, arguments, ..
        } => {
            store.list(arguments).is_empty()
                && matches!(
                    world.source(global.source).known(global.member),
                    Some(Known::Empty)
                )
        }
        _ => false,
    };
    let Some([type_, left, right]) = equality(here, context, equation).await? else {
        return Ok(false);
    };
    if !empty {
        return Ok(false);
    }
    if taken.arguments(world).len() == taken.parameters {
        states(here, inside, (type_, scrutinee_type)).await;
        states(here, inside, (left, scrutinee)).await;
        states(here, inside, (right, value)).await;
        return Ok(true);
    }
    // Of a `type` with an index: the tuple type of the indices and of
    // the type at them, binder by binder.
    let tuple_type = here
        .weak_head(type_)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::TupleType(tuple) = store.node(tuple_type) else {
        return Ok(false);
    };
    let indices = taken.arguments(world).len() - taken.parameters;
    if reader.binders(tuple) != indices + 1 {
        return Ok(false);
    }
    let Some(former_closure) = declared_closure(here, taken, taken.former).await? else {
        return Ok(false);
    };
    let depth_inside = world.depth(inside);
    let bound =
        here.freeze_each((0..indices as u32).map(|index| store.variable(depth_inside + index)));
    let mut of_former = here.freeze(&taken.arguments(world)[..taken.parameters]);
    let mut under = inside;
    for index in 0..indices {
        let binder = reader
            .binder_type(tuple, &bound[..index])
            .await
            .map_err(refuse)?;
        let own = reader
            .binder_type(former_closure, of_former)
            .await
            .map_err(refuse)?;
        states(here, under, (binder, own)).await;
        under = world.bind(under, own, None);
        of_former = here.with(of_former, bound[index]);
    }
    let last = reader.binder_type(tuple, bound).await.map_err(refuse)?;
    let family = store.value(Node::Rigid {
        global: taken.former,
        instance: taken.instance,
        arguments: store.values(of_former),
    });
    states(here, under, (last, family)).await;
    let constructed_type = here
        .weak_head(constructed_type)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::Rigid {
        arguments: constructed_arguments,
        ..
    } = store.node(constructed_type)
    else {
        return Ok(false);
    };
    let constructed_arguments = store.list(constructed_arguments);
    if constructed_arguments.len() != taken.arguments(world).len() {
        return Ok(false);
    }
    let (own_left, own_right) = {
        let mut own_left = taken.arguments(world)[taken.parameters..].to_vec();
        own_left.push(scrutinee);
        let mut own_right = constructed_arguments[taken.parameters..].to_vec();
        own_right.push(value);
        (
            store.value(Node::Tuple(store.values(&own_left))),
            store.value(Node::Tuple(store.values(&own_right))),
        )
    };
    states(here, inside, (left, own_left)).await;
    states(here, inside, (right, own_right)).await;
    Ok(true)
}

/// What the proof of a `match` on a class owes: the context of two
/// values of the quotient's type and a proof that they are related, and
/// the equation of the branch at each, at the motive
/// (`language/syntax.md`, A `match` on a quotient). Where the motive
/// reads the class, the branch at the one is cast to the motive at the
/// other.
#[waits]
pub(crate) fn respected<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    taken: TakenApart,
    motive: Motive,
) -> Result<(Context, Equation), Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let Form::Match {
        branches, default, ..
    } = world.source(here.asked.source).form(here.asked.term)
    else {
        return Err(refuse(Wrong::Malformed));
    };
    let ([of, related, ..], Some(class)) = (taken.arguments(world), taken.constructor(world, 0))
    else {
        return Err(refuse(Wrong::Malformed));
    };
    let context = here.asked.context;
    let depth = world.depth(context);
    let (one, other) = (store.variable(depth), store.variable(depth + 1));
    let relation = reader
        .apply(*related, here.freeze(&[one, other]))
        .await
        .map_err(refuse)?;
    let inside = world.bind(
        world.bind(world.bind(context, *of, None), *of, None),
        relation,
        None,
    );
    let classed = move |value: Value| {
        let mut arguments = taken.arguments(world)[..taken.parameters].to_vec();
        arguments.push(value);
        store.value(Node::Rigid {
            global: class,
            instance: taken.instance,
            arguments: store.values(&arguments),
        })
    };
    let at_one = motive_at(here, motive, classed(one)).await?;
    let at_other = motive_at(here, motive, classed(other)).await?;
    let one_motive = same(here, inside, depth + 3, (at_one, at_other))
        .await
        .map_err(refuse)?;
    let branch = branches
        .get(0)
        .or(default)
        .ok_or_else(|| refuse(Wrong::MissingBranch))?;
    let form = world.source(here.asked.source).branch_form(branch);
    if !form.hypotheses.is_empty() {
        return Err(refuse(Wrong::Hypothesis));
    }
    let environment = world.environment(context);
    let mut sides = [one, other];
    for side in 0..2 {
        let fields: &[Value] = if form.fields() == 1 {
            &[sides[side]]
        } else {
            &[]
        };
        let environment = reader.extended(environment, fields);
        sides[side] = reader
            .evaluate(here.asked.source, Instance::OWN, environment, form.body)
            .await
            .map_err(refuse)?;
    }
    let [left, right] = sides;
    // Where the motive reads the class, the branch at the one is cast to
    // the motive at the other.
    let left = if one_motive {
        left
    } else {
        reader.cast(at_one, at_other, left)
    };
    Ok((
        inside,
        Equation {
            left,
            right,
            left_type: at_other,
            right_type: at_other,
        },
    ))
}

/// The binders of the constructor of a record's type, a `type` of one
/// constructor and no index applied, and the parameters it is read at.
#[waits]
pub(crate) fn record_binders<'w, 'b>(
    here: Here<'w, 'b>,
    former: Global,
    instance: Instance,
    arguments: ValueList,
) -> Result<(Option<Closure>, Vec<Value>), Refusal> {
    let world = here.world;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let Some((Declaration::Former { .. }, _)) = reader.declaration(former).await.map_err(refuse)?
    else {
        return Err(refuse(Wrong::Malformed));
    };
    let block = world.source(former.source);
    let arguments = world.store.list(arguments);
    let [constructor] = *block.constructors(former.member) else {
        return Err(refuse(Wrong::Malformed));
    };
    let constructor = Global {
        source: former.source,
        member: constructor,
    };
    constructor_binders(here, constructor, instance, arguments).await
}

/// The binders of a constructor read under `instance`, and the
/// parameters of its type among `arguments`, which start with them: those
/// of its function type, or none, where its type is no function type.
#[waits]
pub(crate) fn constructor_binders<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    constructor: Global,
    instance: Instance,
    arguments: &'a [Value],
) -> Result<(Option<Closure>, Vec<Value>), Refusal> {
    let world = here.world;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let parameters = reader
        .parameters_of_constructor(constructor)
        .await
        .map_err(refuse)? as usize;
    let parameters = arguments
        .get(..parameters)
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let (declaration, source) = reader
        .declaration_whole(constructor)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let declared = reader
        .evaluate(source, instance, Environment::EMPTY, declaration.type_())
        .await
        .map_err(refuse)?;
    let declared = reader.weak_head(declared).await.map_err(refuse)?;
    match world.store.node(declared) {
        Node::FunctionType { closure, .. } => Ok((Some(closure), parameters.to_vec())),
        _ => Ok((None, parameters.to_vec())),
    }
}

/// How many constructors of the type taken apart fit it, by the
/// unification of its indices, and can be built (rule 5 of Rules),
/// counted up to two. O(the constructors), each one unification and a
/// question of each field.
#[waits]
pub(crate) fn fitting_built<'w, 'b>(
    asked: Asked,
    taken: TakenApart,
    world: &'w World<'b>,
) -> Result<u32, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let mut fitting = 0;
    for number in indices(0..taken.constructor_count(world) as u32) {
        let (fields, context) = {
            let (constructed, fits) = constructor_fits(here, taken, number).await?;
            if !fits {
                continue;
            }
            (Array::of(constructed.fields, world), constructed.context)
        };
        let mut built = true;
        for field in indices(0..fields.len()) {
            let type_ = fields.read(world)[field];
            if never_built(asked, (type_, context), world).await? {
                built = false;
                break;
            }
        }
        fitting += u32::from(built);
        if fitting > 1 {
            break;
        }
    }
    Ok(fitting)
}

/// The constructor of the `type` at the head of `type_` that its indices
/// leave, where they leave exactly one that can be built (rule 5 of
/// Rules): what the search for tokens builds (`language/tokens.md`,
/// Building). None where they leave none or several, or where `type_` is
/// no `type`'s or a quotient's. O(the constructors), each one
/// unification and a question of each field.
#[waits]
pub fn constructor_left<'w, 'b>(
    asked: Asked,
    type_: Value,
    world: &'w World<'b>,
) -> Result<Option<u32>, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let taken = taken_apart(here, type_).await?;
    if taken.quotient {
        return Ok(None);
    }
    let mut left = None;
    for number in indices(0..taken.constructor_count(world) as u32) {
        let (fields, context) = {
            let (constructed, fits) = constructor_fits(here, taken, number).await?;
            if !fits {
                continue;
            }
            (Array::of(constructed.fields, world), constructed.context)
        };
        let mut built = true;
        for field in indices(0..fields.len()) {
            let type_ = fields.read(world)[field];
            if never_built(asked, (type_, context), world).await? {
                built = false;
                break;
            }
        }
        if !built {
            continue;
        }
        if left.is_some() {
            return Ok(None);
        }
        left = Some(number);
    }
    Ok(left)
}

/// The constructor `number` of `taken` over new variables for its fields,
/// and whether it fits the type taken apart: the indices unify.
#[waits]
fn constructor_fits<'w, 'b>(
    here: Here<'w, 'b>,
    taken: TakenApart,
    number: u32,
) -> Result<(Constructed, bool), Refusal> {
    let (value, type_, fields, context) = constructed(here, taken, number, here.asked.context)
        .await
        .map(|constructed| {
            (
                constructed.value,
                constructed.type_,
                here.freeze(&constructed.fields),
                constructed.context,
            )
        })?;
    let indices = here.freeze(&index_equations(here, taken, type_).await?);
    let unifying = Unifying::new(here.reader(), context);
    let fits = unifying
        .unify(indices)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let constructed = Constructed {
        value,
        type_,
        fields: fields.to_vec(),
        context,
    };
    Ok((constructed, fits.is_some()))
}
