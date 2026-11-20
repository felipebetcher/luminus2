//! `match` (`language/syntax.md`, `match`): the dependent eliminator of a
//! `type`.
//!
//! The scrutinee's type is a `type` applied. The motive is a type under
//! one variable of that type, and the `match` has the motive at the
//! scrutinee. For each constructor, the indices of the scrutinee's type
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

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Branch, Branches, Declaration, Form, Known, MemoryFormer, Read, Terms};

use crate::World;
use crate::convert::{Comparison, Converting};
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::actions::{self, Bound};
use crate::features::constants;
use crate::features::held::Held;
use crate::features::properties::proofs::Reading;
use crate::features::termination::{Reached, Reaching};
use crate::features::uses::{
    Binder, Counting, Flow, Hold, Path, Place, Standing, Uses, close, hold_of, never_built,
    runs_something, under,
};
use crate::questions::Infer;
use crate::unify::{Equation, Unifying};
use crate::values::{Closure, Environment, Global, Head, Instance, Node, Value};
use crate::world::{Asked, Context, Missing, Typed, Wrong};

pub struct Matches;
impl Feature for Matches {}

/// The `type` applied that a scrutinee is of.
#[derive(Clone, Debug)]
pub(crate) struct TakenApart {
    former: Global,
    instance: Instance,
    /// The arguments of the type: its parameters, then its indices.
    arguments: Vec<Value>,
    pub(crate) parameters: usize,
    pub(crate) constructors: Vec<Global>,
    /// Whether the type is a quotient, whose one constructor is its
    /// class.
    quotient: bool,
    /// What each field a branch binds is to rule 6: what the scrutinee
    /// is (`actions.rs`).
    pub(crate) fields: Bound,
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
#[derive(Clone, Debug)]
pub(crate) struct Entered {
    /// The fields bound, and what the unification solved in force.
    context: Context,
    pub(crate) fields: usize,
    /// One hypothesis for each, in order.
    equations: Vec<Equation>,
    /// The value the motive is read at.
    at: Value,
}

/// What a constructor is to a `match`.
#[derive(Clone, Debug)]
pub(crate) enum Entry {
    /// No value of it is at the type of the scrutinee.
    Omitted(Entered),
    Fits(Entered),
}

#[rule]
pub(crate) fn infer_match<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Match {
        scrutinee,
        motive,
        branches,
        default,
        respects,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let typed = ask(world.infer(here.part(scrutinee, asked.context, None))).await?;
    let mut reaching = Reaching::default();
    reaching.add(world, typed);
    let scrutinee_type = world.answer(typed).type_;
    // The scrutinee is taken apart, once; in a branch the paths below it
    // are the fields the branch binds (`uses.rs`).
    let mut counting = Counting::default();
    let taken_path = world.flowing_path(typed);
    let taken_flows = counting.add(world, typed);
    let taken_hold = scrutinee_hold(here.asked, (taken_path, scrutinee_type), world).await?;
    let mut budget = Budget::new();
    let mut taken = taken_apart(here, &mut budget, scrutinee_type)?;
    let depth = world.depth(asked.context);
    taken.fields = actions::binding(world.acting(world.answer(typed).reached), depth);
    if branches
        .iter()
        .any(|(number, _)| number as usize >= taken.constructors.len())
    {
        return Err(here.refuse(Wrong::Malformed));
    }
    let motive = world.block.branch_form(motive);
    if motive.names.len() != 1 || !motive.hypotheses.is_empty() {
        return Err(here.refuse(Wrong::Malformed));
    }
    let motive = motive.body;
    let motive_context = world.bind(asked.context, scrutinee_type, None);
    let motive_typed = ask(world.infer(here.erased(motive, motive_context))).await?;
    reaching.add(world, motive_typed);
    here.ends_here(world.standing(motive_typed))?;
    let motive_sort = here.weak_head(&mut budget, world.answer(motive_typed).type_)?;
    let Node::Sort {
        class: motive_class,
        ..
    } = world.store.node(motive_sort)
    else {
        return Err(here.refuse(Wrong::NotAType));
    };
    let scrutinee_value = here.evaluate(&mut budget, asked.context, scrutinee)?;
    // A branch on a subject the checker does not compute is a path it
    // does not decide (`constants.rs`).
    let asked = match asked.standing == Standing::Runs
        && !constants::decided(here, &mut budget, scrutinee_value)?
    {
        true => Asked {
            context: world.branching(asked.context),
            ..asked
        },
        false => asked,
    };
    let here = Here::new(world, asked);
    let motive_value = here.evaluate(&mut budget, motive_context, motive)?;
    let reading = Reading {
        whole: scrutinee_type,
        context: asked.context,
        read: motive_value,
        read_context: motive_context,
        taken_apart: true,
    };
    ask(world.reads_proof(asked, reading)).await?;

    let motive = Motive::Over(motive);
    let scrutinee = (scrutinee_value, scrutinee_type);
    let own: Vec<u32> = branches.iter().map(|(number, _)| number).collect();
    let numbers: Vec<u32> = if default.is_some() {
        own.clone()
    } else {
        (0..taken.constructors.len() as u32).collect()
    };
    let (reached, mut held, mut branched) = constructor_branches(
        asked,
        taken.clone(),
        numbers,
        branches,
        (
            scrutinee,
            TakenUse {
                path: taken_path,
                hold: taken_hold,
                flows: taken_flows.clone(),
            },
        ),
        motive,
        world,
    )
    .await?;
    reaching.add_reached(world, reached);
    if let Some(default) = default {
        let (reached, other, counted) = default_branch(
            asked,
            taken.clone(),
            own,
            default,
            (scrutinee, (taken_path, taken_flows)),
            motive,
            world,
        )
        .await?;
        reaching.add_reached(world, reached);
        held = world.held_both(held, other);
        branched = Some(match branched {
            Some(mut joined) => {
                joined.join(world, counted);
                joined
            }
            None => counted,
        });
    }
    match branched {
        Some(branched) => {
            let looks = looks_at(
                asked,
                (taken.clone(), taken_hold, taken_path, branched.clone()),
                world,
            )
            .await?;
            let flows = counting.add_uses(world, branched.uses(world));
            counting.flow(flows);
            let flows = counting.add_uses(world, looks);
            counting.flow(flows);
        }
        // A `match` with no branch never ends.
        None => counting.diverge(),
    }
    // A class of a quotient read where data is asked owes that related
    // values give one value; a proof owes nothing.
    match (taken.quotient, respects) {
        (false, None) => {}
        (true, None) if motive_class == Some(luminus_terms::Class::Proposition) => {}
        (true, Some(respects)) => {
            let form = world.block.branch_form(respects);
            if form.names.len() != 3 || !form.hypotheses.is_empty() {
                return Err(here.refuse(Wrong::Malformed));
            }
            let (context, equation) = respected(here, &mut budget, &taken, motive)?;
            let typed = ask(world.infer(here.erased(form.body, context))).await?;
            reaching.add(world, typed);
            if !states_equation(
                here,
                &mut budget,
                context,
                world.answer(typed).type_,
                equation,
            )? {
                return Err(here.refuse(Wrong::Hypothesis));
            }
        }
        (true, None) => {
            let at = motive_at(here, &mut budget, motive, scrutinee_value)?;
            if !here
                .reader()
                .is_proposition(&mut budget.work(), at)
                .map_err(|wrong| here.refuse(wrong))?
            {
                return Err(here.refuse(Wrong::Hypothesis));
            }
        }
        (false, Some(_)) => return Err(here.refuse(Wrong::Malformed)),
    }
    let type_ = motive_at(here, &mut budget, motive, scrutinee_value)?;
    Ok(here.typed_counted(type_, reaching, held, counting.uses(world)))
}

/// What a `match` reads of the value it takes apart: the path it is,
/// where it is one, how it is held, and what flows out of it.
#[derive(Clone, Debug)]
pub(crate) struct TakenUse {
    pub(crate) path: Option<Path>,
    pub(crate) hold: Hold,
    pub(crate) flows: Vec<Flow>,
}

/// How the value a `match` takes apart is held: by the class of its
/// type, and the mark of its binder where it is a variable.
#[rule]
pub(crate) fn scrutinee_hold<'b>(
    asked: Asked,
    (path, type_): (Option<Path>, Value),
    world: &World<'b>,
) -> Result<Hold, Refusal> {
    let depth = world.depth(asked.context);
    let mark = path.and_then(|path| {
        let node = world.path_node(path);
        match node.fields.is_empty() && node.level < depth {
            true => world.mark_of(asked.context, depth - 1 - node.level),
            false => None,
        }
    });
    hold_of(asked, (type_, asked.context, mark, asked.standing), world).await
}

/// What a `match` on a value held `hold`, the path `path` where it is
/// one, whose branches used `branches`, says of what it looks at (rule 5
/// of Rules): where it runs, on a value out of the program that is no
/// constant, and more than one constructor that can be built fits the
/// type taken apart, it is refused where its branches run something,
/// and its value flows as one that looks at nothing. A `match` on a
/// value that is no variable of the program, a key, a constant or what
/// is taken out of one (`constants.rs`), is decided in each copy of the
/// definition.
#[rule]
pub(crate) fn looks_at<'b>(
    asked: Asked,
    (taken, hold, path, branches): (TakenApart, Hold, Option<Path>, Counting),
    world: &World<'b>,
) -> Result<Uses, Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let constant = match path {
        Some(path) => world
            .closed_variable(
                &mut budget.work(),
                asked.context,
                world.path_node(path).level,
            )
            .map_err(|wrong| here.refuse(wrong))?,
        None => false,
    };
    if asked.standing != Standing::Runs
        || constant
        || !matches!(hold, Hold::Ghost | Hold::Tracked)
        || taken.constructors.len() < 2
        || fitting_built(asked, taken, world).await? < 2
    {
        return Ok(Uses::default());
    }
    if runs_something(asked, branches, world).await? {
        return Err(world.fault(asked, Wrong::NothingToLookAt));
    }
    Ok(world.looks_at_nothing(asked.term))
}

/// How many constructors of the type taken apart fit it, by the
/// unification of its indices, and can be built (rule 5 of Rules),
/// counted up to two. O(the constructors), each one unification and a
/// question of each field.
#[rule]
fn fitting_built<'b>(asked: Asked, taken: TakenApart, world: &World<'b>) -> Result<u32, Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let mut fitting = 0;
    for number in 0..taken.constructors.len() as u32 {
        let constructed = constructed(here, &mut budget, &taken, number, asked.context)?;
        let indices = index_equations(here, &mut budget, &taken, constructed.type_)?;
        let mut unifying = Unifying::new(here.reader(), constructed.context);
        let fits = unifying
            .unify(&mut budget.work(), indices)
            .map_err(|wrong| here.refuse(wrong))?;
        if fits.is_none() {
            continue;
        }
        let mut built = true;
        for type_ in constructed.fields {
            if never_built(asked, (type_, constructed.context), world).await? {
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

/// The binders a branch closes: the fields it binds, each held as a
/// field of the value taken apart, and the hypotheses after them, which
/// are proofs.
#[rule]
pub(crate) fn branch_binders<'b>(
    asked: Asked,
    (constructor, parameters, (start, fields, context), hold): (
        Option<Global>,
        usize,
        (u32, usize, Context),
        Hold,
    ),
    world: &World<'b>,
) -> Result<(Vec<Binder>, bool), Refusal> {
    let depth = world.depth(context);
    let mut ended = false;
    let marks = constructor.map_or_else(Vec::new, |constructor| {
        let block = world.source(constructor.source);
        match block
            .declaration(constructor.member)
            .map(|declared| block.form(declared.type_()))
        {
            Some(Form::FunctionType { binders, .. }) => (0..binders.len())
                .map(|index| binders.get(index).mark)
                .collect(),
            _ => Vec::new(),
        }
    });
    let mut binders = Vec::new();
    for level in start..depth {
        let index = depth - 1 - level;
        let Some(type_) = world.type_of(context, index) else {
            continue;
        };
        let field = (level - start) as usize;
        let ends = !ended && never_built(asked, (type_, context), world).await?;
        ended |= ends;
        let hold = match field < fields {
            true => {
                let mark = marks.get(parameters + field).copied().flatten();
                let own = hold_of(asked, (type_, context, mark, under(hold)), world).await?;
                hold.field(own)
            }
            false => Hold::Ghost,
        };
        binders.push(Binder {
            level,
            hold,
            type_,
            context,
            site: asked.term,
            ends,
        });
    }
    Ok((binders, ended))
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
/// each read under `asked`'s context: a constructor that fits needs a
/// branch, and one that has a branch is checked with what its
/// unification left, against the motive.
#[rule]
pub(crate) fn constructor_branches<'b>(
    asked: Asked,
    taken: TakenApart,
    numbers: Vec<u32>,
    branches: Branches<'b>,
    (scrutinee, taken_use): ((Value, Value), TakenUse),
    motive: Motive,
    world: &World<'b>,
) -> Result<(Reached, Held, Option<Counting>), Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let mut reaching = Reaching::default();
    let mut held = Held::default();
    let mut joined: Option<Counting> = None;
    let start = world.depth(asked.context);
    let TakenUse {
        path: taken_path,
        hold: taken_hold,
        flows: taken_flows,
    } = taken_use;
    for number in numbers {
        let branch = branches.get(number);
        let entry = enter(here, &mut budget, &taken, number, scrutinee)?;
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
        let (context, reached) = hypotheses(asked, entered.clone(), form.hypotheses, world).await?;
        reaching.add_reached(world, reached);
        let expected = motive_at(here, &mut budget, motive, entered.at)?;
        let typed = ask(world.check(here.part(form.body, context, Some(expected)))).await?;
        held = world.held_both(held, reaching.add_passing(world, typed));
        // Where nothing is counted, a branch only mentions.
        if here.uncounted() {
            let mut counting = Counting::default();
            counting.add(world, typed);
            let counting = counting.mentioned(start);
            joined = Some(match joined {
                Some(mut joined) => {
                    joined.join(world, counting);
                    joined
                }
                None => counting,
            });
            continue;
        }
        // The scrutinee is taken apart, once, where a branch of a
        // constructor is taken.
        let mut counting = Counting::default();
        counting.pass(world, typed);
        let fields: Vec<u32> = (start..start + entered.fields as u32).collect();
        if let Some(path) = taken_path {
            counting.through(world, path, &fields);
        }
        counting.place(here, taken_flows.clone(), Place::Once)?;
        let constructor = taken.constructors.get(number as usize).copied();
        let (mut binders, ended) = branch_binders(
            asked,
            (
                constructor,
                taken.parameters,
                (start, entered.fields, context),
                taken_hold,
            ),
            world,
        )
        .await?;
        // A branch no value reaches never returns, and owes nothing.
        if !fits {
            for binder in &mut binders {
                binder.ends = false;
            }
        }
        if ended || !fits {
            counting.diverge();
        }
        let counting = close(asked, (counting, binders), world).await?;
        joined = Some(match joined {
            Some(mut joined) => {
                joined.join(world, counting);
                joined
            }
            None => counting,
        });
    }
    Ok((reaching.reached(), held, joined))
}

/// The hypotheses of the branch of a constructor, each the `Equal` of an
/// equation its unification left, in order: the context of the branch
/// with them bound.
#[rule]
pub(crate) fn hypotheses<'b>(
    asked: Asked,
    entered: Entered,
    stated: Terms<'b>,
    world: &World<'b>,
) -> Result<(Context, Reached), Refusal> {
    let here = Here::new(world, asked);
    if stated.len() != entered.equations.len() {
        return Err(here.refuse(Wrong::Hypothesis));
    }
    let mut budget = Budget::new();
    let mut reaching = Reaching::default();
    let mut context = entered.context;
    // An iterator of its own: no borrow is held across a question.
    for (position, equation) in entered.equations.clone().into_iter().enumerate() {
        let type_term = stated.get(position);
        let typed = ask(world.infer(here.erased(type_term, context))).await?;
        reaching.add(world, typed);
        here.type_level(&mut budget, typed)?;
        let type_ = in_context(here, context).evaluate(&mut budget, context, type_term)?;
        if !states_equation(here, &mut budget, context, type_, equation)? {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        context = world.bind(context, type_, None);
    }
    Ok((context, reaching.reached()))
}

/// The default branch, of every constructor not in `own`: it refines
/// nothing, and its hypotheses, where it states them, say that the
/// scrutinee is no value of each constructor of `own`.
#[rule]
pub(crate) fn default_branch<'b>(
    asked: Asked,
    taken: TakenApart,
    own: Vec<u32>,
    default: Branch,
    ((scrutinee_value, scrutinee_type), (taken_path, taken_flows)): (
        (Value, Value),
        (Option<Path>, Vec<Flow>),
    ),
    motive: Motive,
    world: &World<'b>,
) -> Result<(Reached, Held, Counting), Refusal> {
    let here = Here::new(world, asked);
    let mut budget = Budget::new();
    let mut reaching = Reaching::default();
    let form = world.block.branch_form(default);
    if form.fields() != 0 || !(form.hypotheses.is_empty() || form.hypotheses.len() == own.len()) {
        return Err(here.refuse(Wrong::Hypothesis));
    }
    let mut context = asked.context;
    for (position, number) in own
        .clone()
        .into_iter()
        .enumerate()
        .take(form.hypotheses.len())
    {
        let type_term = form.hypotheses.get(position);
        let typed = ask(world.infer(here.erased(type_term, context))).await?;
        reaching.add(world, typed);
        here.type_level(&mut budget, typed)?;
        let stated = here.evaluate(&mut budget, context, type_term)?;
        if !states_exclusion(
            here,
            &mut budget,
            context,
            stated,
            &taken,
            number,
            (scrutinee_value, scrutinee_type),
        )? {
            return Err(here.refuse(Wrong::Hypothesis));
        }
        context = world.bind(context, stated, None);
    }
    let expected = motive_at(here, &mut budget, motive, scrutinee_value)?;
    let typed = ask(world.check(here.part(form.body, context, Some(expected)))).await?;
    let held = reaching.add_passing(world, typed);
    let mut counting = Counting::default();
    if !here.uncounted() {
        counting.pass(world, typed);
        // The scrutinee given back to the default branch stands where
        // the branch puts it; one the branch does not name is taken
        // apart there.
        if !taken_path.is_some_and(|path| counting.uses_path(path)) {
            counting.place(here, taken_flows, Place::Once)?;
        }
        let start = world.depth(asked.context);
        let (binders, ended) =
            branch_binders(asked, (None, 0, (start, 0, context), Hold::Ghost), world).await?;
        if ended {
            counting.diverge();
        }
        counting = close(asked, (counting, binders), world).await?;
    } else {
        counting.add(world, typed);
        counting = counting.mentioned(world.depth(asked.context));
    }
    Ok((reaching.reached(), held, counting))
}

/// The question of this rule, read in `context`: its reader holds the
/// refinements of that context.
fn in_context<'w, 'b>(here: Here<'w, 'b>, context: Context) -> Here<'w, 'b> {
    Here::new(here.world, here.part(here.asked.term, context, None))
}

/// The motive at `value`: its body under the context of the `match` and
/// the value.
fn motive_at(
    here: Here<'_, '_>,
    budget: &mut Budget,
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
            &mut budget.work(),
            crate::values::Source::Work,
            Instance::OWN,
            environment,
            motive,
        )
        .map_err(|wrong| here.refuse(wrong))
}

/// The `type` applied a value of `type_` is taken apart by. A type of
/// another head has no constructors to look at.
pub(crate) fn taken_apart(
    here: Here<'_, '_>,
    budget: &mut Budget,
    type_: Value,
) -> Result<TakenApart, Refusal> {
    let world = here.world;
    let reader = here.reader();
    let type_ = here.weak_head(budget, type_)?;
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
    let arguments = world.store.list(arguments).to_vec();
    if arguments.len() < parameters as usize {
        return Err(here.refuse(Wrong::Malformed));
    }
    let constructors = block
        .constructors(former.member)
        .iter()
        .map(|member| Global {
            source: former.source,
            member: *member,
        })
        .collect();
    Ok(TakenApart {
        former,
        instance,
        arguments,
        parameters: parameters as usize,
        constructors,
        quotient,
        fields: Bound::CLOSED,
    })
}

/// The closure of the declared type of a member of the type taken
/// apart, where it is a function type.
fn declared_closure(
    here: Here<'_, '_>,
    budget: &mut Budget,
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
            &mut budget.work(),
            global.source,
            taken.instance,
            Environment::EMPTY,
            declaration.type_(),
        )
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
    budget: &mut Budget,
    taken: &TakenApart,
    number: u32,
    context: Context,
) -> Result<Constructed, Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = here.reader();
    let refuse = |wrong| here.refuse(wrong);
    let constructor = taken.constructors[number as usize];
    let mut arguments = taken.arguments[..taken.parameters].to_vec();
    let mut fields = Vec::new();
    let mut context = context;
    let type_ = match declared_closure(here, budget, taken, constructor)? {
        Some(closure) => {
            let count = reader.binders(closure);
            if count < taken.parameters {
                return Err(refuse(Wrong::Malformed));
            }
            for _ in taken.parameters..count {
                let field_type = reader
                    .binder_type(&mut budget.work(), closure, &arguments)
                    .map_err(refuse)?;
                arguments.push(store.variable(world.depth(context)));
                fields.push(field_type);
                context =
                    world.bind_bound(context, (field_type, None), Held::default(), taken.fields);
            }
            reader
                .result(&mut budget.work(), closure, &arguments)
                .map_err(refuse)?
        }
        None if taken.parameters == 0 => {
            let declaration = world
                .source(constructor.source)
                .declaration(constructor.member)
                .ok_or_else(|| refuse(Wrong::Malformed))?;
            reader
                .evaluate(
                    &mut budget.work(),
                    constructor.source,
                    taken.instance,
                    Environment::EMPTY,
                    declaration.type_(),
                )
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
    budget: &mut Budget,
    taken: &TakenApart,
    other: Value,
) -> Result<Vec<Equation>, Refusal> {
    if taken.arguments.len() == taken.parameters {
        return Ok(Vec::new());
    }
    let world = here.world;
    let reader = here.reader();
    let refuse = |wrong| here.refuse(wrong);
    let other = here.weak_head(budget, other)?;
    let Node::Rigid {
        global, arguments, ..
    } = world.store.node(other)
    else {
        return Err(refuse(Wrong::Malformed));
    };
    let other = world.store.list(arguments).to_vec();
    if global != taken.former || other.len() != taken.arguments.len() {
        return Err(refuse(Wrong::Malformed));
    }
    let Some(closure) = declared_closure(here, budget, taken, taken.former)? else {
        return Err(refuse(Wrong::Malformed));
    };
    let mut equations = Vec::with_capacity(other.len() - taken.parameters);
    for position in taken.parameters..other.len() {
        equations.push(Equation {
            left: taken.arguments[position],
            right: other[position],
            left_type: reader
                .binder_type(&mut budget.work(), closure, &taken.arguments[..position])
                .map_err(refuse)?,
            right_type: reader
                .binder_type(&mut budget.work(), closure, &other[..position])
                .map_err(refuse)?,
        });
    }
    Ok(equations)
}

/// Whether the constructor `number` fits the type of the scrutinee, and
/// what its branch is checked with.
pub(crate) fn enter(
    here: Here<'_, '_>,
    budget: &mut Budget,
    taken: &TakenApart,
    number: u32,
    (scrutinee, scrutinee_type): (Value, Value),
) -> Result<Entry, Refusal> {
    let refuse = |wrong| here.refuse(wrong);
    let constructed = constructed(here, budget, taken, number, here.asked.context)?;
    let indices = index_equations(here, budget, taken, constructed.type_)?;
    let whole = Equation {
        left: scrutinee,
        right: constructed.value,
        left_type: scrutinee_type,
        right_type: constructed.type_,
    };
    let mut unifying = Unifying::new(here.reader(), constructed.context);
    let mut work = budget.work();
    let fitted = match unifying.unify(&mut work, indices.clone()).map_err(refuse)? {
        Some(left) if left.is_empty() => unifying
            .unify(&mut work, vec![whole])
            .map_err(refuse)?
            .map(|left| (left, constructed.value)),
        Some(left) => Some((left, scrutinee)),
        None => None,
    };
    let fields = constructed.fields.len();
    let Some((left, at)) = fitted else {
        // No value of the constructor is at the type: its branch is
        // checked under the equations it began with, nothing solved.
        let mut began = indices;
        began.push(whole);
        let unifying = Unifying::new(here.reader(), constructed.context);
        return Ok(Entry::Omitted(Entered {
            context: constructed.context,
            fields,
            equations: one_typed(&unifying, &mut work, began).map_err(refuse)?,
            at: scrutinee,
        }));
    };
    let context = here
        .world
        .refine(constructed.context, unifying.refinements());
    Ok(Entry::Fits(Entered {
        context,
        fields,
        equations: one_typed(&unifying, &mut work, left).map_err(refuse)?,
        at,
    }))
}

/// The equations that are hypotheses: those whose two sides have one
/// type.
fn one_typed(
    unifying: &Unifying<'_, '_>,
    work: &mut crate::evaluate::Work<'_>,
    equations: Vec<Equation>,
) -> Result<Vec<Equation>, Wrong> {
    let mut kept = Vec::with_capacity(equations.len());
    for equation in equations {
        if unifying.same(work, equation.left_type, equation.right_type)? {
            kept.push(equation);
        }
    }
    Ok(kept)
}

/// A comparison read in `context`, its levels aside: what a branch
/// states is at every level.
fn converting<'w, 'b>(here: Here<'w, 'b>, context: Context) -> Converting<'w, 'b> {
    Converting::levels_aside(here.reader_in(context))
}

/// The type, the left and the right side of an `Equal`, where `value`
/// is one: the former the library names `Equal` applied.
fn equality(
    here: Here<'_, '_>,
    budget: &mut Budget,
    context: Context,
    value: Value,
) -> Result<Option<[Value; 3]>, Refusal> {
    let world = here.world;
    let value = in_context(here, context).weak_head(budget, value)?;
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
fn states_equation(
    here: Here<'_, '_>,
    budget: &mut Budget,
    context: Context,
    stated: Value,
    equation: Equation,
) -> Result<bool, Refusal> {
    let Some(sides) = equality(here, budget, context, stated)? else {
        return Ok(false);
    };
    let mut converting = converting(here, context);
    let depth = here.world.depth(context);
    for (stated, own) in sides
        .into_iter()
        .zip([equation.left_type, equation.left, equation.right])
    {
        if !converting
            .compare(&mut budget.work(), depth, stated, own, Comparison::Same)
            .map_err(|wrong| here.refuse(wrong))?
        {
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
    budget: &mut Budget,
    context: Context,
    stated: Value,
    taken: &TakenApart,
    number: u32,
    (scrutinee, scrutinee_type): (Value, Value),
) -> Result<bool, Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = in_context(here, context).reader();
    let refuse = |wrong| here.refuse(wrong);
    let stated = here.weak_head(budget, stated)?;
    let Node::FunctionType { closure, .. } = store.node(stated) else {
        return Ok(false);
    };
    // The binders of the stated type and the fields of the constructor
    // are one run of variables, from the depth of the context.
    let constructed = constructed(here, budget, taken, number, context)?;
    let fields = constructed.fields.len();
    if reader.binders(closure) != fields + 1 {
        return Ok(false);
    }
    let depth = world.depth(context);
    let variables: Vec<Value> = (0..=fields as u32)
        .map(|index| store.variable(depth + index))
        .collect();
    let mut converting = converting(here, context);
    let mut same = |budget: &mut Budget, at: u32, left: Value, right: Value| {
        converting
            .compare(&mut budget.work(), at, left, right, Comparison::Same)
            .map_err(refuse)
    };
    for (index, field_type) in constructed.fields.iter().enumerate() {
        let binder = reader
            .binder_type(&mut budget.work(), closure, &variables[..index])
            .map_err(refuse)?;
        if !same(budget, depth + index as u32, binder, *field_type)? {
            return Ok(false);
        }
    }
    let equation = reader
        .binder_type(&mut budget.work(), closure, &variables[..fields])
        .map_err(refuse)?;
    let result = reader
        .result(&mut budget.work(), closure, &variables)
        .map_err(refuse)?;
    let inside = depth + fields as u32 + 1;
    let result = here.weak_head(budget, result)?;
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
    let Some([type_, left, right]) = equality(here, budget, context, equation)? else {
        return Ok(false);
    };
    if !empty {
        return Ok(false);
    }
    if taken.arguments.len() == taken.parameters {
        return Ok(same(budget, inside, type_, scrutinee_type)?
            && same(budget, inside, left, scrutinee)?
            && same(budget, inside, right, constructed.value)?);
    }
    // Of a `type` with an index: the tuple type of the indices and of
    // the type at them, binder by binder.
    let tuple_type = here.weak_head(budget, type_)?;
    let Node::TupleType(tuple) = store.node(tuple_type) else {
        return Ok(false);
    };
    let indices = taken.arguments.len() - taken.parameters;
    if reader.binders(tuple) != indices + 1 {
        return Ok(false);
    }
    let Some(former_closure) = declared_closure(here, budget, taken, taken.former)? else {
        return Ok(false);
    };
    let mut bound: Vec<Value> = Vec::with_capacity(indices);
    let mut of_former = taken.arguments[..taken.parameters].to_vec();
    for index in 0..indices {
        let at = inside + index as u32;
        let binder = reader
            .binder_type(&mut budget.work(), tuple, &bound)
            .map_err(refuse)?;
        let own = reader
            .binder_type(&mut budget.work(), former_closure, &of_former)
            .map_err(refuse)?;
        if !same(budget, at, binder, own)? {
            return Ok(false);
        }
        let variable = store.variable(at);
        bound.push(variable);
        of_former.push(variable);
    }
    let last = reader
        .binder_type(&mut budget.work(), tuple, &bound)
        .map_err(refuse)?;
    let family = store.value(Node::Rigid {
        global: taken.former,
        instance: taken.instance,
        arguments: store.values(&of_former),
    });
    let at = inside + indices as u32;
    if !same(budget, at, last, family)? {
        return Ok(false);
    }
    let constructed_type = here.weak_head(budget, constructed.type_)?;
    let Node::Rigid {
        arguments: constructed_arguments,
        ..
    } = store.node(constructed_type)
    else {
        return Ok(false);
    };
    let constructed_arguments = store.list(constructed_arguments).to_vec();
    if constructed_arguments.len() != taken.arguments.len() {
        return Ok(false);
    }
    let mut own_left = taken.arguments[taken.parameters..].to_vec();
    own_left.push(scrutinee);
    let mut own_right = constructed_arguments[taken.parameters..].to_vec();
    own_right.push(constructed.value);
    let own_left = store.value(Node::Tuple(store.values(&own_left)));
    let own_right = store.value(Node::Tuple(store.values(&own_right)));
    Ok(same(budget, inside, left, own_left)? && same(budget, inside, right, own_right)?)
}

/// What the proof of a `match` on a class owes: the context of two
/// values of the quotient's type and a proof that they are related, and
/// the equation of the branch at each, at the motive
/// (`language/syntax.md`, A `match` on a quotient). Where the motive
/// reads the class, the branch at the one is cast to the motive at the
/// other.
fn respected(
    here: Here<'_, '_>,
    budget: &mut Budget,
    taken: &TakenApart,
    motive: Motive,
) -> Result<(Context, Equation), Refusal> {
    let world = here.world;
    let store = &world.store;
    let reader = here.reader();
    let refuse = |wrong| here.refuse(wrong);
    let Form::Match {
        branches, default, ..
    } = world.block.form(here.asked.term)
    else {
        return Err(refuse(Wrong::Malformed));
    };
    let ([of, related, ..], Some(&class)) = (&taken.arguments[..], taken.constructors.first())
    else {
        return Err(refuse(Wrong::Malformed));
    };
    let context = here.asked.context;
    let depth = world.depth(context);
    let (one, other) = (store.variable(depth), store.variable(depth + 1));
    let relation = reader
        .apply(&mut budget.work(), *related, &[one, other])
        .map_err(refuse)?;
    let inside = world.bind(
        world.bind(world.bind(context, *of, None), *of, None),
        relation,
        None,
    );
    let classed = |value: Value| {
        let mut arguments = taken.arguments[..taken.parameters].to_vec();
        arguments.push(value);
        store.value(Node::Rigid {
            global: class,
            instance: taken.instance,
            arguments: store.values(&arguments),
        })
    };
    let at_one = motive_at(here, budget, motive, classed(one))?;
    let at_other = motive_at(here, budget, motive, classed(other))?;
    let mut converting = converting(here, inside);
    let one_motive = converting
        .compare(
            &mut budget.work(),
            depth + 3,
            at_one,
            at_other,
            Comparison::Same,
        )
        .map_err(refuse)?;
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
                &mut budget.work(),
                crate::values::Source::Work,
                Instance::OWN,
                reader.extended(environment, fields),
                form.body,
            )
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
