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

use luminus_rules::{Array, Refusal, ask, indices, rule};
use luminus_terms::{Branch, Branches, Declaration, Form, Known, MemoryFormer, Read, Terms};

use crate::World;
use crate::convert::Comparison;
use crate::features::answers::{Event, Fields, Holding, Parts, Stands, event, place};
use crate::features::{Here, never_built, stepped};
use crate::unify::{Equation, Unifying};
use crate::values::{Closure, Environment, Global, Head, Instance, Node, Value, Values};
use crate::waiting::RunFromPlain;
use crate::waiting::{Budget, Work};
use crate::world::{Asked, Context, Missing, Variable, Wrong};

/// The `type` applied that a scrutinee is of.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TakenApart {
    former: Global,
    instance: Instance,
    /// The arguments of the type: its parameters, then its indices.
    arguments: Values,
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
#[rule]
#[allow(clippy::too_many_arguments)]
pub(crate) fn constructor_branches<'b>(
    asked: Asked,
    parent: Parts,
    taken: TakenApart,
    numbers: Array<u32>,
    branches: Branches<'b>,
    scrutinee: (Value, Value),
    motive: Motive,
    world: &World<'b>,
) -> Result<Option<Parts>, Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let mut joined: Option<Parts> = None;
    let start = world.depth(asked.context);
    for at in indices(0..numbers.len()) {
        let number = numbers.read(world)[at];
        let branch = branches.get(number);
        let step = move |work: &mut Work<'_>| enter(here, work, &taken, number, scrutinee);
        let entry;
        (budget, entry) = stepped(asked, budget, step, world).await?;
        let (entered, branch, fits) = match (entry, branch) {
            (Entry::Omitted(_), None) => continue,
            (Entry::Fits(_), None) => return Err(here.refuse(Wrong::MissingBranch)),
            (Entry::Omitted(entered), Some(branch)) => (entered, branch, false),
            (Entry::Fits(entered), Some(branch)) => (entered, branch, true),
        };
        let form = world.block.branch_form(branch);
        if form.fields() != entered.fields {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        let (context, mut parts) =
            hypotheses(asked, (parent, entered, form.hypotheses), world).await?;
        let at = entered.at;
        let step = move |work: &mut Work<'_>| motive_at(here, work, motive, at);
        let expected;
        (budget, expected) = stepped(asked, budget, step, world).await?;
        let typed = {
            let answered = ask(world.check(here.part(form.body, context, Some(expected)))).await?;
            parts.part(answered)
        };
        parts = place(asked, (parts, typed, Stands::Value), world).await?;
        // The scrutinee is taken apart, once, where a branch of a
        // constructor is taken; where nothing is counted, a branch only
        // mentions.
        if !here.uncounted() {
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
        }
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
#[rule]
pub(crate) fn hypotheses<'b>(
    asked: Asked,
    (mut parts, entered, stated): (Parts, Entered, Terms<'b>),
    world: &World<'b>,
) -> Result<(Context, Parts), Refusal> {
    let here = Here::new(world, asked);
    if stated.len() != entered.equations.len() {
        return Err(here.refuse(Wrong::Hypothesis));
    }
    let mut budget = Budget::new();
    let mut context = entered.context;
    for position in indices(0..entered.equations.len()) {
        let equation = entered.equations.read(world)[position];
        let type_term = stated.get(position);
        let typed = {
            let answered = ask(world.infer(here.erased(type_term, context))).await?;
            parts.part(answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let step = move |work: &mut Work<'_>| {
            here.sort_level(work, type_type)
                .map_err(|wrong| here.refuse(wrong))?;
            let type_ = in_context(here, context)
                .evaluate(work, context, type_term)
                .map_err(|wrong| here.refuse(wrong))?;
            Ok((
                type_,
                states_equation(here, work, context, type_, equation)?,
            ))
        };
        let (type_, states);
        (budget, (type_, states)) = stepped(asked, budget, step, world).await?;
        if !states {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        context = world.bind(context, type_, None);
    }
    Ok((context, parts))
}

/// The default branch, of every constructor not in `own`, placed into
/// `parent`, a branch of the rule: it refines nothing, and its hypotheses, where it
/// states them, say that the scrutinee is no value of each constructor
/// of `own`.
#[rule]
pub(crate) fn default_branch<'b>(
    asked: Asked,
    (parent, taken): (Parts, TakenApart),
    own: Array<u32>,
    default: Branch,
    (scrutinee_value, scrutinee_type): (Value, Value),
    motive: Motive,
    world: &World<'b>,
) -> Result<Parts, Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let mut parts = parent;
    let form = world.block.branch_form(default);
    if form.fields() != 0 || !(form.hypotheses.is_empty() || form.hypotheses.len() == own.len()) {
        return Err(here.refuse(Wrong::Hypothesis));
    }
    let mut context = asked.context;
    for position in indices(0..own.len().min(form.hypotheses.len())) {
        let number = own.read(world)[position];
        let type_term = form.hypotheses.get(position);
        let typed = {
            let answered = ask(world.infer(here.erased(type_term, context))).await?;
            parts.part(answered)
        };
        let type_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let step = move |work: &mut Work<'_>| {
            here.sort_level(work, type_type)
                .map_err(|wrong| here.refuse(wrong))?;
            let stated = here
                .evaluate(work, context, type_term)
                .map_err(|wrong| here.refuse(wrong))?;
            let excludes = states_exclusion(
                here,
                work,
                context,
                stated,
                &taken,
                number,
                (scrutinee_value, scrutinee_type),
            )?;
            Ok((stated, excludes))
        };
        let (stated, excludes);
        (budget, (stated, excludes)) = stepped(asked, budget, step, world).await?;
        if !excludes {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        context = world.bind(context, stated, None);
    }
    let step = move |work: &mut Work<'_>| motive_at(here, work, motive, scrutinee_value);
    let (_, expected) = stepped(asked, budget, step, world).await?;
    let typed = {
        let answered = ask(world.check(here.part(form.body, context, Some(expected)))).await?;
        parts.part(answered)
    };
    parts = place(asked, (parts, typed, Stands::Value), world).await?;
    if !here.uncounted() {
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
    }
    event(asked, (parts, Event::Close), world).await
}

/// The question of this rule, read in `context`: its reader holds the
/// refinements of that context.
fn in_context<'w, 'b>(here: Here<'w, 'b>, context: Context) -> Here<'w, 'b> {
    Here::new(here.world, here.part(here.asked.term, context, None))
}

/// The motive at `value`: its body under the context of the `match` and
/// the value.
pub(crate) fn motive_at(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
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
        .evaluate(
            crate::values::Source::Work,
            Instance::OWN,
            environment,
            motive,
        )
        .driven(work)
        .map_err(|wrong| here.refuse(wrong))
}

/// The `type` applied a value of `type_` is taken apart by. A type of
/// another head has no constructors to look at.
pub(crate) fn taken_apart(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    type_: Value,
) -> Result<TakenApart, Refusal> {
    let world = here.world;
    let reader = here.reader();
    let type_ = here
        .weak_head(work, type_)
        .map_err(|wrong| here.refuse(wrong))?;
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
            return Err(here.refuse(Wrong::Missing(Missing::AddressMatched)));
        }
        _ => return Err(here.refuse(Wrong::NotInductive)),
    };
    let Some(Declaration::Former { parameters, .. }) = reader.declaration(former) else {
        return Err(here.refuse(Wrong::NotInductive));
    };
    let block = world.source(former.source);
    let quotient = matches!(block.known(former.member), Some(Known::Quotient { .. }));
    if world.store.list(arguments).len() < parameters as usize {
        return Err(here.refuse(Wrong::Malformed));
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
fn declared_closure(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    taken: &TakenApart,
    global: Global,
) -> Result<Option<Closure>, Refusal> {
    let reader = here.reader();
    let declaration = here
        .world
        .source(global.source)
        .declaration(global.member)
        .ok_or_else(|| here.refuse(Wrong::Malformed))?;
    let declared = reader
        .evaluate(
            global.source,
            taken.instance,
            Environment::EMPTY,
            declaration.type_(),
        )
        .driven(work)
        .map_err(|wrong| here.refuse(wrong))?;
    Ok(match here.world.store.node(declared) {
        Node::FunctionType { closure, .. } => Some(closure),
        _ => None,
    })
}

/// The constructor `number` of the type taken apart, at its parameters,
/// over new variables for its fields bound in `context`.
fn constructed(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    taken: &TakenApart,
    number: u32,
    context: Context,
) -> Result<Constructed, Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let constructor = taken
        .constructor(world, number)
        .expect("a constructor of the type");
    let mut arguments = taken.arguments(world)[..taken.parameters].to_vec();
    let mut fields = Vec::new();
    let mut context = context;
    let type_ = match declared_closure(here, work, taken, constructor)? {
        Some(closure) => {
            let count = reader.binders(closure);
            if count < taken.parameters {
                return Err(refuse(Wrong::Malformed));
            }
            for _ in taken.parameters..count {
                let field_type = reader
                    .binder_type_slice(closure, &arguments)
                    .driven(work)
                    .map_err(refuse)?;
                arguments.push(store.variable(world.depth(context)));
                fields.push(field_type);
                context = world.bind_variable(context, (field_type, None), taken.fields);
            }
            reader
                .result_slice(closure, &arguments)
                .driven(work)
                .map_err(refuse)?
        }
        None if taken.parameters == 0 => {
            let declaration = world
                .source(constructor.source)
                .declaration(constructor.member)
                .ok_or_else(|| refuse(Wrong::Malformed))?;
            reader
                .evaluate(
                    constructor.source,
                    taken.instance,
                    Environment::EMPTY,
                    declaration.type_(),
                )
                .driven(work)
                .map_err(refuse)?
        }
        None => return Err(refuse(Wrong::Malformed)),
    };
    let value = reader.constructed(constructor, taken.instance, &arguments);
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
fn index_equations(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    taken: &TakenApart,
    other: Value,
) -> Result<Vec<Equation>, Refusal> {
    let world = here.world;
    if taken.arguments(world).len() == taken.parameters {
        return Ok(Vec::new());
    }
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let other = here
        .weak_head(work, other)
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::Rigid {
        global, arguments, ..
    } = world.store.node(other)
    else {
        return Err(refuse(Wrong::Malformed));
    };
    let other = world.store.list(arguments).to_vec();
    if global != taken.former || other.len() != taken.arguments(world).len() {
        return Err(refuse(Wrong::Malformed));
    }
    let Some(closure) = declared_closure(here, work, taken, taken.former)? else {
        return Err(refuse(Wrong::Malformed));
    };
    let mut equations = Vec::with_capacity(other.len() - taken.parameters);
    for position in taken.parameters..other.len() {
        equations.push(Equation {
            left: taken.arguments(world)[position],
            right: other[position],
            left_type: reader
                .binder_type_slice(closure, &taken.arguments(world)[..position])
                .driven(work)
                .map_err(refuse)?,
            right_type: reader
                .binder_type_slice(closure, &other[..position])
                .driven(work)
                .map_err(refuse)?,
        });
    }
    Ok(equations)
}

/// Whether the constructor `number` fits the type of the scrutinee, and
/// what its branch is checked with.
pub(crate) fn enter(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    taken: &TakenApart,
    number: u32,
    (scrutinee, scrutinee_type): (Value, Value),
) -> Result<Entry, Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let constructed = constructed(here, work, taken, number, here.asked.context)?;
    let indices = index_equations(here, work, taken, constructed.type_)?;
    let whole = Equation {
        left: scrutinee,
        right: constructed.value,
        left_type: scrutinee_type,
        right_type: constructed.type_,
    };
    let unifying = Unifying::new(here.reader(), constructed.context);
    let fitted = match unifying.unified(&indices).driven(work).map_err(refuse)? {
        Some((unifying, left)) if left.is_empty() => unifying
            .unified(&[whole])
            .driven(work)
            .map_err(refuse)?
            .map(|(unifying, left)| (unifying, left, constructed.value)),
        Some((unifying, left)) => Some((unifying, left, scrutinee)),
        None => None,
    };
    let fields = constructed.fields.len();
    let Some((unifying, left, at)) = fitted else {
        // No value of the constructor is at the type: its branch is
        // checked under the equations it began with, nothing solved.
        let mut began = indices;
        began.push(whole);
        let unifying = Unifying::new(here.reader(), constructed.context);
        return Ok(Entry::Omitted(Entered {
            context: constructed.context,
            fields,
            equations: Array::of(
                one_typed(unifying, work, began).map_err(refuse)?,
                here.world,
            ),
            at: scrutinee,
        }));
    };
    let context = here
        .world
        .refine(constructed.context, unifying.refinements());
    Ok(Entry::Fits(Entered {
        context,
        fields,
        equations: Array::of(one_typed(unifying, work, left).map_err(refuse)?, here.world),
        at,
    }))
}

/// The equations that are hypotheses: those whose two sides have one
/// type.
fn one_typed(
    unifying: Unifying<'_, '_>,
    work: &mut Work<'_>,
    equations: Vec<Equation>,
) -> Result<Vec<Equation>, Wrong> {
    let mut kept = Vec::with_capacity(equations.len());
    for equation in equations {
        if unifying
            .same(equation.left_type, equation.right_type)
            .driven(work)?
        {
            kept.push(equation);
        }
    }
    Ok(kept)
}

/// Whether `left` and `right` are one, read in `context` at `depth`,
/// their levels aside: what a branch states is at every level.
fn same(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    context: Context,
    depth: u32,
    (left, right): (Value, Value),
) -> Result<bool, Wrong> {
    (here.reader_in(context))
        .compare(depth, left, right, Comparison::Same)
        .driven(work)
}

/// The type, the left and the right side of an `Equal`, where `value`
/// is one: the former the library names `Equal` applied.
fn equality(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    context: Context,
    value: Value,
) -> Result<Option<[Value; 3]>, Refusal> {
    let world = here.world;
    let value = in_context(here, context)
        .weak_head(work, value)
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

/// Whether `stated`, read in `context`, is the `Equal` of an equation:
/// at its type, of its left side and its right side. Levels aside: an
/// equality is at every level.
pub(crate) fn states_equation(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    context: Context,
    stated: Value,
    equation: Equation,
) -> Result<bool, Refusal> {
    let Some(sides) = equality(here, work, context, stated)? else {
        return Ok(false);
    };
    let depth = here.world.depth(context);
    for (stated, own) in sides
        .into_iter()
        .zip([equation.left_type, equation.left, equation.right])
    {
        if !same(here, work, context, depth, (stated, own)).map_err(|wrong| here.refuse(wrong))? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `stated`, read in `context`, says that the scrutinee is no
/// value of the constructor `number`: `function (fields, Equal(scrutinee,
/// .C(fields))) -> Empty`, the fields at their types; of a `type` with an
/// index, the `Equal` of the tuples of the indices and the value, at the
/// tuple type of the indices and of the type at them.
fn states_exclusion(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    context: Context,
    stated: Value,
    taken: &TakenApart,
    number: u32,
    (scrutinee, scrutinee_type): (Value, Value),
) -> Result<bool, Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = in_context(here, context).reader();
    let refuse = move |wrong| here.refuse(wrong);
    let stated = here
        .weak_head(work, stated)
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::FunctionType { closure, .. } = store.node(stated) else {
        return Ok(false);
    };
    // The binders of the stated type and the fields of the constructor
    // are one run of variables, from the depth of the context.
    let constructed = constructed(here, work, taken, number, context)?;
    let fields = constructed.fields.len();
    if reader.binders(closure) != fields + 1 {
        return Ok(false);
    }
    let depth = world.depth(context);
    let variables: Vec<Value> = (0..=fields as u32)
        .map(|index| store.variable(depth + index))
        .collect();
    let same = |work: &mut Work<'_>, at: u32, left: Value, right: Value| {
        same(here, work, context, at, (left, right)).map_err(refuse)
    };
    for (index, field_type) in constructed.fields.iter().enumerate() {
        let binder = reader
            .binder_type_slice(closure, &variables[..index])
            .driven(work)
            .map_err(refuse)?;
        if !same(work, depth + index as u32, binder, *field_type)? {
            return Ok(false);
        }
    }
    let equation = reader
        .binder_type_slice(closure, &variables[..fields])
        .driven(work)
        .map_err(refuse)?;
    let result = reader
        .result_slice(closure, &variables)
        .driven(work)
        .map_err(refuse)?;
    let inside = depth + fields as u32 + 1;
    let result = here
        .weak_head(work, result)
        .map_err(|wrong| here.refuse(wrong))?;
    let empty = match store.node(result) {
        Node::Rigid {
            global, arguments, ..
        } => {
            arguments == crate::values::Values::NONE
                && matches!(
                    world.source(global.source).known(global.member),
                    Some(Known::Empty)
                )
        }
        _ => false,
    };
    let Some([type_, left, right]) = equality(here, work, context, equation)? else {
        return Ok(false);
    };
    if !empty {
        return Ok(false);
    }
    if taken.arguments(world).len() == taken.parameters {
        return Ok(same(work, inside, type_, scrutinee_type)?
            && same(work, inside, left, scrutinee)?
            && same(work, inside, right, constructed.value)?);
    }
    // Of a `type` with an index: the tuple type of the indices and of
    // the type at them, binder by binder.
    let tuple_type = here
        .weak_head(work, type_)
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::TupleType(tuple) = store.node(tuple_type) else {
        return Ok(false);
    };
    let indices = taken.arguments(world).len() - taken.parameters;
    if reader.binders(tuple) != indices + 1 {
        return Ok(false);
    }
    let Some(former_closure) = declared_closure(here, work, taken, taken.former)? else {
        return Ok(false);
    };
    let mut bound: Vec<Value> = Vec::with_capacity(indices);
    let mut of_former = taken.arguments(world)[..taken.parameters].to_vec();
    for index in 0..indices {
        let at = inside + index as u32;
        let binder = reader
            .binder_type_slice(tuple, &bound)
            .driven(work)
            .map_err(refuse)?;
        let own = reader
            .binder_type_slice(former_closure, &of_former)
            .driven(work)
            .map_err(refuse)?;
        if !same(work, at, binder, own)? {
            return Ok(false);
        }
        let variable = store.variable(at);
        bound.push(variable);
        of_former.push(variable);
    }
    let last = reader
        .binder_type_slice(tuple, &bound)
        .driven(work)
        .map_err(refuse)?;
    let family = store.value(Node::Rigid {
        global: taken.former,
        instance: taken.instance,
        arguments: store.values(&of_former),
    });
    let at = inside + indices as u32;
    if !same(work, at, last, family)? {
        return Ok(false);
    }
    let constructed_type = here
        .weak_head(work, constructed.type_)
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::Rigid {
        arguments: constructed_arguments,
        ..
    } = store.node(constructed_type)
    else {
        return Ok(false);
    };
    let constructed_arguments = store.list(constructed_arguments).to_vec();
    if constructed_arguments.len() != taken.arguments(world).len() {
        return Ok(false);
    }
    let mut own_left = taken.arguments(world)[taken.parameters..].to_vec();
    own_left.push(scrutinee);
    let mut own_right = constructed_arguments[taken.parameters..].to_vec();
    own_right.push(constructed.value);
    let own_left = store.value(Node::Tuple(store.values(&own_left)));
    let own_right = store.value(Node::Tuple(store.values(&own_right)));
    Ok(same(work, inside, left, own_left)? && same(work, inside, right, own_right)?)
}

/// What the proof of a `match` on a class owes: the context of two
/// values of the quotient's type and a proof that they are related, and
/// the equation of the branch at each, at the motive
/// (`language/syntax.md`, A `match` on a quotient). Where the motive
/// reads the class, the branch at the one is cast to the motive at the
/// other.
pub(crate) fn respected(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    taken: &TakenApart,
    motive: Motive,
) -> Result<(Context, Equation), Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let Form::Match {
        branches, default, ..
    } = world.block.form(here.asked.term)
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
        .apply_slice(*related, &[one, other])
        .driven(work)
        .map_err(refuse)?;
    let inside = world.bind(
        world.bind(world.bind(context, *of, None), *of, None),
        relation,
        None,
    );
    let classed = |value: Value| {
        let mut arguments = taken.arguments(world)[..taken.parameters].to_vec();
        arguments.push(value);
        store.value(Node::Rigid {
            global: class,
            instance: taken.instance,
            arguments: store.values(&arguments),
        })
    };
    let at_one = motive_at(here, work, motive, classed(one))?;
    let at_other = motive_at(here, work, motive, classed(other))?;
    let one_motive = same(here, work, inside, depth + 3, (at_one, at_other)).map_err(refuse)?;
    let branch = branches
        .get(0)
        .or(default)
        .ok_or_else(|| refuse(Wrong::MissingBranch))?;
    let form = world.block.branch_form(branch);
    if !form.hypotheses.is_empty() {
        return Err(refuse(Wrong::Hypothesis));
    }
    let environment = world.environment(context);
    let mut branch_at = |value: Value| {
        let fields: &[Value] = if form.fields() == 1 { &[value] } else { &[] };
        reader
            .evaluate(
                crate::values::Source::Work,
                Instance::OWN,
                reader.extended(environment, fields),
                form.body,
            )
            .driven(work)
            .map_err(refuse)
    };
    let left = branch_at(one)?;
    let right = branch_at(other)?;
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
pub(crate) fn record_binders(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    former: Global,
    instance: Instance,
    arguments: crate::values::Values,
) -> Result<(Closure, Vec<Value>), Refusal> {
    let world = here.world;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let Some(Declaration::Former { .. }) = reader.declaration(former) else {
        return Err(refuse(Wrong::Malformed));
    };
    let block = world.source(former.source);
    let arguments = world.store.list(arguments).to_vec();
    let [constructor] = *block.constructors(former.member) else {
        return Err(refuse(Wrong::Malformed));
    };
    let constructor = Global {
        source: former.source,
        member: constructor,
    };
    constructor_binders(here, work, constructor, instance, arguments)
}

/// The binders of a constructor read under `instance`, and the
/// parameters of its type among `arguments`, which start with them.
pub(crate) fn constructor_binders(
    here: Here<'_, '_>,
    work: &mut Work<'_>,
    constructor: Global,
    instance: Instance,
    arguments: Vec<Value>,
) -> Result<(Closure, Vec<Value>), Refusal> {
    let world = here.world;
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let parameters = reader
        .parameters_of_constructor(constructor)
        .map_err(refuse)? as usize;
    let parameters = arguments
        .get(..parameters)
        .ok_or_else(|| refuse(Wrong::Malformed))?
        .to_vec();
    let declaration = world
        .source(constructor.source)
        .declaration(constructor.member)
        .ok_or_else(|| refuse(Wrong::Malformed))?;
    let declared = reader
        .evaluate(
            constructor.source,
            instance,
            Environment::EMPTY,
            declaration.type_(),
        )
        .driven(work)
        .map_err(refuse)?;
    match world.store.node(declared) {
        Node::FunctionType { closure, .. } => Ok((closure, parameters)),
        _ => Err(refuse(Wrong::Malformed)),
    }
}

/// How many constructors of the type taken apart fit it, by the
/// unification of its indices, and can be built (rule 5 of Rules),
/// counted up to two. O(the constructors), each one unification and a
/// question of each field.
#[rule]
pub(crate) fn fitting_built<'b>(
    asked: Asked,
    taken: TakenApart,
    world: &World<'b>,
) -> Result<u32, Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let mut fitting = 0;
    for number in indices(0..taken.constructor_count(world) as u32) {
        let step = move |work: &mut Work<'_>| {
            let constructed = constructed(here, work, &taken, number, asked.context)?;
            let indices = index_equations(here, work, &taken, constructed.type_)?;
            let unifying = Unifying::new(here.reader(), constructed.context);
            let fits = unifying
                .unified(&indices)
                .driven(work)
                .map_err(|wrong| here.refuse(wrong))?;
            Ok((constructed, fits.is_some()))
        };
        let (fields, context) = {
            let (spent, (constructed, fits)) = stepped(asked, budget, step, world).await?;
            budget = spent;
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
