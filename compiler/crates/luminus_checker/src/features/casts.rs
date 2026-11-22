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

use crate::waiting::RefusingFromPlain;
use luminus_rules::waits;
use luminus_rules::{Array, Feature, Refusal, ask, indices, rule};
use luminus_terms::{Form, Read};

use crate::World;
use crate::convert::Comparison;
use crate::equality::Equality;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::features::{Here, computed};
use crate::questions::Infer;
use crate::values::{Node, Value};
use crate::waiting::RunFromPlain;
use crate::waiting::{Budget, Work};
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
    let mut parts = Parts::default();
    let mut sides = Array::new();
    for at in indices(0..2) {
        let side = [from, to][at];
        let typed = {
            let answered = ask(world.infer(here.erased(side, context))).await?;
            parts.part(answered)
        };
        let side_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let step = move |work: &mut Work<'_>| {
            here.sort_level(side_type).driven(work)?;
            here.evaluate(context, side).driven(work)
        };
        let value;
        (budget, value) = computed(asked, budget, step, world).await?;
        sides = sides.with(value, world);
    }
    let sides = [sides.read(world)[0], sides.read(world)[1]];
    // A proof has to end.
    let typed = {
        let answered = ask(world.infer(here.erased(proof, context))).await?;
        parts.part(answered)
    };
    let proved = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let both = (sides[0], sides[1]);
    let step = move |work: &mut Work<'_>| {
        Ok(proves(here, context, proved, both)
            .driven_refusing(work, move |wrong| here.refuse(wrong)))
    };
    computed(asked, budget, step, world).await?.1?;
    // A cast is the value it casts.
    let typed = {
        let answered = ask(world.check(here.part(value, context, Some(sides[0])))).await?;
        parts.part(answered)
    };
    let parts = place(asked, (parts, typed, Stands::Value), world).await?;
    answer(asked, (parts, sides[1]), world).await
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
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.erased(family, context))).await?;
        parts.part(answered)
    };
    let family_type = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let step = move |work: &mut Work<'_>| {
        let family_type = reader.read_type(family_type).driven(work)?;
        let Node::FunctionType { closure, .. } = world.store.node(family_type) else {
            return Err(Wrong::Malformed);
        };
        if reader.binders(closure) != 1 {
            return Err(Wrong::Malformed);
        }
        Ok((
            closure,
            reader.binder_type_slice(closure, &[]).driven(work)?,
        ))
    };
    let (closure, binder);
    (budget, (closure, binder)) = computed(asked, budget, step, world).await?;
    let mut sides = Array::new();
    for at in indices(0..2) {
        let side = [left, right][at];
        let typed = {
            let answered = ask(world.check(Asked {
                expected: Some(binder),
                ..here.erased(side, context)
            }))
            .await?;
            parts.part(answered)
        };
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let step = move |work: &mut Work<'_>| here.evaluate(context, side).driven(work);
        let value;
        (budget, value) = computed(asked, budget, step, world).await?;
        sides = sides.with(value, world);
    }
    let sides = [sides.read(world)[0], sides.read(world)[1]];
    let left_side = sides[0];
    let step = move |work: &mut Work<'_>| {
        let sort = reader.result_slice(closure, &[left_side]).driven(work)?;
        here.sort_level(sort).driven(work)?;
        Ok(sort)
    };
    let sort;
    (budget, sort) = computed(asked, budget, step, world).await?;
    // What `ap` gives is a proof, which has to end.
    let typed = {
        let answered = ask(world.infer(here.erased(proof, context))).await?;
        parts.part(answered)
    };
    let proved = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let both = (sides[0], sides[1]);
    let step = move |work: &mut Work<'_>| {
        let equality = match proves(here, context, proved, both)
            .driven_refusing(work, move |wrong| here.refuse(wrong))
        {
            Ok(equality) => equality,
            Err(refusal) => return Ok(Err(refusal)),
        };
        let function = here.evaluate(context, family).driven(work)?;
        let one = reader.apply_slice(function, &[both.0]).driven(work)?;
        let other = reader.apply_slice(function, &[both.1]).driven(work)?;
        Ok(Ok((equality, one, other)))
    };
    let (_, made) = computed(asked, budget, step, world).await?;
    let (equality, one, other) = made?;
    let type_ = reader.equal_at(equality.former, sort, one, other);
    answer(asked, (parts, type_), world).await
}

/// Refuses unless `proved` is an `Equal` of the two sides, in either
/// order, their levels aside; the equality, where it is.
#[waits]
fn proves<'w, 'b>(
    here: Here<'w, 'b>,
    context: Context,
    proved: Value,
    (left, right): (Value, Value),
) -> Result<Equality, Refusal> {
    let reader = here.reader_in(context);
    let refuse = move |wrong| here.refuse(wrong);
    let proved = reader.weak_head(proved).await.map_err(refuse)?;
    let Some(equality) = reader.as_equality(proved) else {
        return Err(refuse(Wrong::Mismatch {
            found: None,
            expected: proved,
        }));
    };
    let depth = here.world.depth(context);
    for (one, other) in [(left, right), (right, left)] {
        let mut same = true;
        for (stated, side) in [(equality.left, one), (equality.right, other)] {
            if !reader
                .compare(depth, stated, side, Comparison::Same)
                .await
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
