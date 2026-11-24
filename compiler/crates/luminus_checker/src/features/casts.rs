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

use luminus_rules::{Array, Feature, InRun, Refusal, ask, indices, region, waits};
use luminus_terms::{Form, Term};

use crate::World;
use crate::convert::Comparison;
use crate::equality::Equality;
use crate::evaluate::Reader;
use crate::features::Here;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::questions::Infer;
use crate::values::{Closure, Node, Value};
use crate::world::{Asked, Context, Typed, Wrong};

pub struct Casts;
impl Feature for Casts {}

#[waits]
pub(crate) fn infer_cast<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::Cast {
        from,
        to,
        proof,
        value,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let context = asked.context;
    let mut parts = Parts::default();
    let mut sides = Array::new();
    for at in indices(0..2) {
        let side = [from, to][at];
        let typed = {
            let part_question = world.infer(here.part(side, context, None));
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        let side_type = typed.type_(world);
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let (_, value) = here
            .type_written(side_type, (context, side))
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        sides = sides.with(value, world);
    }
    let sides = [sides.read(world)[0], sides.read(world)[1]];
    // A proof has to end.
    let typed = {
        let part_question = world.infer(here.part(proof, context, None));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let proved = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let both = (sides[0], sides[1]);
    proves(here, context, proved, both).await?;
    // A cast is the value it casts.
    let typed = {
        let part_question = world.check(here.part(value, context, Some(sides[0])));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let parts = place(asked, (parts, typed, Stands::Value), world).await?;
    answer(asked, (parts, sides[1]), world).await
}

#[waits]
pub(crate) fn infer_ap<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::Ap {
        family,
        left,
        right,
        proof,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let context = asked.context;
    let reader = here.reader();
    let mut parts = Parts::default();
    let typed = {
        let part_question = world.infer(here.part(family, context, None));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let family_type = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let (closure, binder) = family_binder(reader, family_type)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let mut sides = Array::new();
    for at in indices(0..2) {
        let side = [left, right][at];
        let typed = {
            let part_question = world.check(Asked {
                expected: Some(binder),
                ..here.part(side, context, None)
            });
            let answered = ask(part_question).await?;
            parts.part(part_question, answered)
        };
        parts = place(asked, (parts, typed, Stands::Erased), world).await?;
        let value = here
            .evaluate(context, side)
            .await
            .map_err(|wrong| here.refuse(wrong))?;
        sides = sides.with(value, world);
    }
    let sides = [sides.read(world)[0], sides.read(world)[1]];
    let left_side = sides[0];
    let sort = family_sort(here, reader, closure, left_side)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    // What `ap` gives is a proof, which has to end.
    let typed = {
        let part_question = world.infer(here.part(proof, context, None));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let proved = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let both = (sides[0], sides[1]);
    let (equality, one, other) =
        family_at_sides((here, reader), (context, family), proved, both).await?;
    let type_ = reader.equal_at(equality.former, sort, one, other);
    answer(asked, (parts, type_), world).await
}

/// The closure of `family_type`, a function type of one binder, and the
/// type of that binder.
#[waits]
fn family_binder<'w, 'b>(
    reader: Reader<'w, 'b>,
    family_type: Value,
) -> Result<(Closure, Value), Wrong> {
    let family_type = reader.read_type(family_type).await?;
    let Node::FunctionType { closure, .. } = reader.world.store.node_as_it_stands(family_type)
    else {
        return Err(Wrong::Malformed);
    };
    if reader.binders(closure) != 1 {
        return Err(Wrong::Malformed);
    }
    Ok((closure, reader.binder_type(closure, &[]).await?))
}

/// The result of the family of `closure` at `left_side`, checked to be a
/// type.
#[waits]
fn family_sort<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    closure: Closure,
    left_side: Value,
) -> Result<Value, Wrong> {
    let sort = reader.result(closure, reader.freeze(&[left_side])).await?;
    here.sort_level(sort).await?;
    Ok(sort)
}

/// The equality `proved` states of the two sides, and the family, the
/// value of `family` read in `context`, at each side; a refusal where
/// `proved` is no such equality.
#[waits]
fn family_at_sides<'w, 'b>(
    (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
    (context, family): (Context, Term),
    proved: Value,
    both: (Value, Value),
) -> Result<(Equality, Value, Value), Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let equality = proves(here, context, proved, both).await?;
    let function = here.evaluate(context, family).await.map_err(refuse)?;
    let one = reader
        .apply(function, reader.freeze(&[both.0]))
        .await
        .map_err(refuse)?;
    let other = reader
        .apply(function, reader.freeze(&[both.1]))
        .await
        .map_err(refuse)?;
    Ok((equality, one, other))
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
    let Some(equality) = reader.as_equality(proved.value()) else {
        return Err(refuse(Wrong::Mismatch {
            found: None,
            expected: proved.value(),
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
        found: Some(proved.value()),
        expected: proved.value(),
    }))
}
