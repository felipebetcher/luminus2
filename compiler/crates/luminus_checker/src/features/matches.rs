//! `match` (`language/syntax.md`, `match`): the dependent eliminator of a
//! `type`. The scrutinee's type is a `type` applied, and the `match` has
//! its motive, a type under one variable of that type, at the scrutinee.
//! Its branches are those of taking the scrutinee apart
//! (`taking_apart.rs`), each against the motive at the constructor.
//!
//! Time: that of taking the scrutinee apart, beside the parts.

use crate::values::Value;
use luminus_rules::Root;
use luminus_rules::waits;
use luminus_rules::{Array, Boxed, Feature, Refusal, ask, rule};
use luminus_terms::Form;
use luminus_terms::Term;

use crate::World;
use crate::compile_time::decided;
use crate::features::answers::{Event, Parts, Stands, answer, event, place};
use crate::features::properties::proofs::Reading;
use crate::features::taking_apart::{
    Motive, constructor_branches, default_branch, motive_at, respected, states_equation,
    taken_apart,
};
use crate::features::{Here, computed, evaluated, stepped, weak_head};
use crate::questions::Infer;
use crate::values::Node;
use crate::waiting::Budget;
use crate::world::{Asked, Standing, Typed, Wrong};

pub struct Matches;
impl Feature for Matches {}

#[rule]
pub(crate) fn infer_match<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Match {
        scrutinee,
        motive,
        branches,
        default,
        respects,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    // The scrutinee is taken apart, once; in a branch the paths below it
    // are the fields the branch binds (`uses.rs`).
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.part(scrutinee, asked.context, None))).await?;
        parts.part(answered)
    };
    let scrutinee_type = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::TakenApart), world).await?;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(taken_apart(here.in_run(region), scrutinee_type))
    };
    let (mut budget, mut taken) = stepped(asked, Budget::new(), step, world).await?;
    taken.fields = parts.bound().0;
    if branches
        .iter()
        .any(|(number, _)| number as usize >= taken.constructor_count(world))
    {
        return Err(here.refuse(Wrong::Malformed));
    }
    let motive = world.source(asked.source).branch_form(motive);
    if motive.names.len() != 1 || !motive.hypotheses.is_empty() {
        return Err(here.refuse(Wrong::Malformed));
    }
    let motive = motive.body;
    let motive_context = world.bind(asked.context, scrutinee_type, None);
    let motive_typed = {
        let answered = ask(world.infer(here.erased(motive, motive_context))).await?;
        parts.part(answered)
    };
    let motive_type = motive_typed.type_(world);
    parts = place(asked, (parts, motive_typed, Stands::Erased), world).await?;
    let motive_sort;
    (budget, motive_sort) = weak_head(asked, budget, motive_type, world).await?;
    let Node::Sort {
        class: motive_class,
        ..
    } = world.store.node(motive_sort)
    else {
        return Err(here.refuse(Wrong::NotAType));
    };
    let runs = asked.standing == Standing::Runs;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(scrutinee_read(here.in_run(region), scrutinee, runs))
    };
    let (scrutinee_value, undecided);
    (budget, (scrutinee_value, undecided)) = computed(asked, budget, step, world).await?;
    // A branch on a subject the checker does not compute is a path it
    // does not decide (`constants.rs`).
    let asked = match undecided {
        true => Asked {
            context: world.branching(asked.context),
            ..asked
        },
        false => asked,
    };
    let here = Here::new(world, asked);
    let motive_value;
    (budget, motive_value) = evaluated(asked, budget, (motive_context, motive), world).await?;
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
    let own = Array::of(branches.iter().map(|(number, _)| number), world);
    let numbers = if default.is_some() {
        own
    } else {
        Array::of(0..taken.constructor_count(world) as u32, world)
    };
    let mut branched = constructor_branches(
        asked,
        parts.branch(),
        taken,
        numbers,
        branches,
        scrutinee,
        motive,
        world,
    )
    .await?;
    if let Some(default) = default {
        let other = default_branch(
            asked,
            (parts.branch(), taken),
            own,
            default,
            scrutinee,
            motive,
            world,
        )
        .await?;
        branched = Some(match branched {
            Some(joined) => joined.join(world, other),
            None => other,
        });
    }
    // A `match` with no branch never ends.
    let met = Event::Branches {
        branches: branched.map(|branched| Boxed::new(branched, world)),
        taken,
        rest: false,
    };
    parts = event(asked, (parts, met), world).await?;
    // A class of a quotient read where data is asked owes that related
    // values give one value; a proof owes nothing.
    match (taken.quotient, respects) {
        (false, None) => {}
        (true, None) if motive_class == Some(luminus_terms::Class::Proposition) => {}
        (true, Some(respects)) => {
            let form = world.source(asked.source).branch_form(respects);
            if form.names.len() != 3 || !form.hypotheses.is_empty() {
                return Err(here.refuse(Wrong::Malformed));
            }
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(respected(here.in_run(region), taken, motive))
            };
            let (context, equation);
            (budget, (context, equation)) = stepped(asked, budget, step, world).await?;
            let typed = {
                let answered = ask(world.infer(here.erased(form.body, context))).await?;
                parts.part(answered)
            };
            let stated = typed.type_(world);
            parts = place(asked, (parts, typed, Stands::Erased), world).await?;
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(states_equation(
                    here.in_run(region),
                    context,
                    stated,
                    equation,
                ))
            };
            let states;
            (budget, states) = stepped(asked, budget, step, world).await?;
            if !states {
                return Err(here.refuse(Wrong::Hypothesis));
            }
        }
        (true, None) => {
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(motive_proposition(
                    here.in_run(region),
                    motive,
                    scrutinee_value,
                ))
            };
            let proposition;
            (budget, proposition) = stepped(asked, budget, step, world).await?;
            if !proposition {
                return Err(here.refuse(Wrong::Hypothesis));
            }
        }
        (false, Some(_)) => return Err(here.refuse(Wrong::Malformed)),
    }
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(motive_at(here.in_run(region), motive, scrutinee_value))
    };
    let (_, type_) = stepped(asked, budget, step, world).await?;
    answer(asked, (parts, type_), world).await
}

/// The value of the scrutinee, read where `here` stands, and whether a
/// match that `runs` takes it apart where the checker does not compute
/// it.
#[waits]
fn scrutinee_read<'w, 'b>(
    here: Here<'w, 'b>,
    scrutinee: Term,
    runs: bool,
) -> Result<(Value, bool), Wrong> {
    let value = here.evaluate(here.asked.context, scrutinee).await?;
    Ok((value, runs && !decided(here.reader(), value).await?))
}

/// Whether the motive at `scrutinee_value` is a proposition.
#[waits]
fn motive_proposition<'w, 'b>(
    here: Here<'w, 'b>,
    motive: Motive,
    scrutinee_value: Value,
) -> Result<bool, Refusal> {
    let at = motive_at(here, motive, scrutinee_value).await?;
    here.reader()
        .is_proposition(at)
        .await
        .map_err(|wrong| here.refuse(wrong))
}
