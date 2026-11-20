//! `cast` and `ap` (`language/theory.md`, Cast, Ap): only the checker
//! writes them.
//!
//! A `cast(A, B, e, x)` is of `B`, where `A` and `B` are types, `e` is a
//! proof of `Equal(A, B)` and `x` is of `A`. An `ap(F, a, b, e)` proves
//! `Equal(F(a), F(b))` at the sort `F` gives, where `F` is a function of
//! one binder, `a` and `b` are of its binder's type and `e` is a proof of
//! `Equal(a, b)`. The proof of either states its two sides in either
//! order, at any level: equality is symmetric, and no rule reads the
//! proof. Neither adds a fact about levels of its own.
//!
//! How a cast computes, and what an `Equal` stands for, is `equality.rs`.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Form, Read};

use crate::World;
use crate::convert::{Comparison, Converting};
use crate::equality::Equality;
use crate::evaluate::Budget;
use crate::features::Here;
use crate::features::termination::Reaching;
use crate::questions::Infer;
use crate::values::{Node, Value};
use crate::world::{Asked, Context, Typed, Wrong};

pub struct Casts;
impl Feature for Casts {}

#[rule]
pub(crate) fn infer_cast<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Cast {
        from,
        to,
        proof,
        value,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let context = asked.context;
    let mut budget = Budget::new();
    let mut reaching = Reaching::default();
    let mut sides = Vec::with_capacity(2);
    for side in [from, to] {
        let typed = ask(world.infer(here.erased(side, context))).await?;
        reaching.add(world, typed);
        here.type_level(&mut budget, typed)?;
        sides.push(here.evaluate(&mut budget, context, side)?);
    }
    let typed = ask(world.infer(here.erased(proof, context))).await?;
    reaching.add(world, typed);
    // A proof has to end.
    here.ends_here(world.standing(typed))?;
    proves(
        here,
        &mut budget,
        context,
        world.answer(typed).type_,
        (sides[0], sides[1]),
    )?;
    let typed = ask(world.check(here.part(value, context, Some(sides[0])))).await?;
    let held = reaching.add_passing(world, typed);
    // A cast is the value it casts.
    let uses = world.answer(typed).uses;
    Ok(here.typed_counted(sides[1], reaching, held, uses))
}

#[rule]
pub(crate) fn infer_ap<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Ap {
        family,
        left,
        right,
        proof,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let context = asked.context;
    let reader = here.reader();
    let mut budget = Budget::new();
    let mut reaching = Reaching::default();
    let typed = ask(world.infer(here.erased(family, context))).await?;
    reaching.add(world, typed);
    let family_type = reader
        .read_type(&mut budget.work(), world.answer(typed).type_)
        .map_err(|wrong| here.refuse(wrong))?;
    let Node::FunctionType { closure, .. } = world.store.node(family_type) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    if reader.binders(closure) != 1 {
        return Err(here.refuse(Wrong::Malformed));
    }
    let binder = reader
        .binder_type(&mut budget.work(), closure, &[])
        .map_err(|wrong| here.refuse(wrong))?;
    let mut sides = Vec::with_capacity(2);
    for side in [left, right] {
        let typed = ask(world.check(Asked {
            expected: Some(binder),
            ..here.erased(side, context)
        }))
        .await?;
        reaching.add(world, typed);
        sides.push(here.evaluate(&mut budget, context, side)?);
    }
    let sort = reader
        .result(&mut budget.work(), closure, &sides[..1])
        .map_err(|wrong| here.refuse(wrong))?;
    here.sort_level(&mut budget, sort)?;
    let typed = ask(world.infer(here.erased(proof, context))).await?;
    reaching.add(world, typed);
    // What `ap` gives is a proof, which has to end.
    here.ends_here(reaching.reached())?;
    let equality = proves(
        here,
        &mut budget,
        context,
        world.answer(typed).type_,
        (sides[0], sides[1]),
    )?;
    let function = here.evaluate(&mut budget, context, family)?;
    let mut at = |side: Value| {
        reader
            .apply(&mut budget.work(), function, &[side])
            .map_err(|wrong| here.refuse(wrong))
    };
    let (one, other) = (at(sides[0])?, at(sides[1])?);
    Ok(here.typed_reaching(reader.equal_at(equality.former, sort, one, other), reaching))
}

/// Refuses unless `proved` is an `Equal` of the two sides, in either
/// order, their levels aside; the equality, where it is.
fn proves(
    here: Here<'_, '_>,
    budget: &mut Budget,
    context: Context,
    proved: Value,
    (left, right): (Value, Value),
) -> Result<Equality, Refusal> {
    let reader = here.reader_in(context);
    let refuse = |wrong| here.refuse(wrong);
    let proved = reader
        .weak_head(&mut budget.work(), proved)
        .map_err(refuse)?;
    let Some(equality) = reader.as_equality(proved) else {
        return Err(refuse(Wrong::Mismatch {
            found: None,
            expected: proved,
        }));
    };
    let depth = here.world.depth(context);
    for (one, other) in [(left, right), (right, left)] {
        let mut converting = Converting::levels_aside(reader);
        let mut same = true;
        for (stated, side) in [(equality.left, one), (equality.right, other)] {
            if !converting
                .compare(&mut budget.work(), depth, stated, side, Comparison::Same)
                .map_err(refuse)?
            {
                same = false;
                break;
            }
        }
        if same {
            return Ok(equality);
        }
    }
    Err(refuse(Wrong::Mismatch {
        found: Some(proved),
        expected: proved,
    }))
}
