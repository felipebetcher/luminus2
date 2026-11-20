//! `match` (`language/syntax.md`, `match`): the dependent eliminator of a
//! `type`. The scrutinee's type is a `type` applied, and the `match` has
//! its motive, a type under one variable of that type, at the scrutinee.
//! Its branches are those of taking the scrutinee apart
//! (`taking_apart.rs`), each against the motive at the constructor.
//!
//! Time: that of taking the scrutinee apart, beside the parts.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Form, Read};

use crate::World;
use crate::compile_time::decided;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::answers::{Event, Parts, Stands, answer, event, place};
use crate::features::properties::proofs::Reading;
use crate::features::taking_apart::{
    Motive, constructor_branches, default_branch, motive_at, respected, states_equation,
    taken_apart,
};
use crate::questions::Infer;
use crate::values::Node;
use crate::world::{Asked, Standing, Typed, Wrong};

pub struct Matches;
impl Feature for Matches {}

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
    // The scrutinee is taken apart, once; in a branch the paths below it
    // are the fields the branch binds (`uses.rs`).
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.part(scrutinee, asked.context, None))).await?;
        parts.part(answered)
    };
    let scrutinee_type = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::TakenApart), world).await?;
    let mut budget = Budget::new();
    let mut taken = taken_apart(here, &mut budget, scrutinee_type)?;
    taken.fields = parts.bound().0;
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
    let motive_typed = {
        let answered = ask(world.infer(here.erased(motive, motive_context))).await?;
        parts.part(answered)
    };
    let motive_type = motive_typed.type_(world);
    parts = place(asked, (parts, motive_typed, Stands::Erased), world).await?;
    let motive_sort = here.weak_head(&mut budget, motive_type)?;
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
        && !decided(here.reader(), &mut budget, scrutinee_value)
            .map_err(|wrong| here.refuse(wrong))?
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
    let mut branched = constructor_branches(
        asked,
        parts.branch(),
        taken.clone(),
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
            (parts.branch(), taken.clone()),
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
        branches: branched.map(Box::new),
        taken: taken.clone(),
        rest: false,
    };
    parts = event(asked, (parts, met), world).await?;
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
            let typed = {
                let answered = ask(world.infer(here.erased(form.body, context))).await?;
                parts.part(answered)
            };
            let stated = typed.type_(world);
            parts = place(asked, (parts, typed, Stands::Erased), world).await?;
            if !states_equation(here, &mut budget, context, stated, equation)? {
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
    answer(asked, (parts, type_), world).await
}
