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

use luminus_rules::Root;
use luminus_rules::{Array, Feature, Refusal, ask, indices, rule};
use luminus_rules::{Values, waits};
use luminus_terms::{Form, Read, Term};

use crate::World;
use crate::convert::Comparison;
use crate::equality::Equality;
use crate::evaluate::Reader;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::features::{Here, computed, stepped};
use crate::questions::Infer;
use crate::values::{Closure, Node, Value};
use crate::waiting::Budget;
use crate::world::{Asked, Context, Typed, Wrong};

pub struct Casts;
impl Feature for Casts {}

#[rule]
pub(crate) fn infer_cast<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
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
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(here.in_run(region).type_written(side_type, (context, side)))
        };
        let value;
        (budget, (_, value)) = computed(asked, budget, step, world).await?;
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
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(proves(here.in_run(region), context, proved, both))
    };
    stepped(asked, budget, step, world).await?;
    // A cast is the value it casts.
    let typed = {
        let answered = ask(world.check(here.part(value, context, Some(sides[0])))).await?;
        parts.part(answered)
    };
    let parts = place(asked, (parts, typed, Stands::Value), world).await?;
    answer(asked, (parts, sides[1]), world).await
}

#[rule]
pub(crate) fn infer_ap<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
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
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(family_binder(reader.in_run(region), family_type))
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
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(here.in_run(region).evaluate(context, side))
        };
        let value;
        (budget, value) = computed(asked, budget, step, world).await?;
        sides = sides.with(value, world);
    }
    let sides = [sides.read(world)[0], sides.read(world)[1]];
    let left_side = sides[0];
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(family_sort(
            here.in_run(region),
            reader.in_run(region),
            closure,
            left_side,
        ))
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
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(family_at_sides(
            (here.in_run(region), reader.in_run(region)),
            (context, family),
            proved,
            both,
        ))
    };
    let (_, made) = computed(asked, budget, step, world).await?;
    let (equality, one, other) = made?;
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
    let Node::FunctionType { closure, .. } = reader.world.store.node(family_type) else {
        return Err(Wrong::Malformed);
    };
    if reader.binders(closure) != 1 {
        return Err(Wrong::Malformed);
    }
    Ok((
        closure,
        reader.binder_type_values(closure, Values::new(run)).await?,
    ))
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
    let sort = reader
        .result_values(closure, Values::of(run, &[left_side]))
        .await?;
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
) -> Result<Result<(Equality, Value, Value), Refusal>, Wrong> {
    let equality = match proves(here, context, proved, both).await {
        Ok(equality) => equality,
        Err(refusal) => return Ok(Err(refusal)),
    };
    let function = here.evaluate(context, family).await?;
    let one = reader
        .apply_values(function, Values::of(run, &[both.0]))
        .await?;
    let other = reader
        .apply_values(function, Values::of(run, &[both.1]))
        .await?;
    Ok(Ok((equality, one, other)))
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
