//! A `type` read as the type of its former, a constructor read as its
//! type, and `Self` (`language/syntax.md`, Inductive types).
//!
//! - **The former's type**: the sort of the class the `type`'s mark
//!   states, or `Type`, where it writes no parameter; else a function type
//!   over its parameters, of a kind the checker finds, to that sort.
//! - **A constructor's type**: a function type that runs, over the
//!   former's parameters, then its fields, to its result: the one it
//!   writes, or `Self`. One of no binder is its result alone. The
//!   parameters are the binders of the `type` its constructors repeat;
//!   the rest are indices, which each constructor's result gives
//!   (`frame.rs`, `stated_parameters`).
//! - **`Self`**: the former applied to its parameters, the first
//!   variables of the constructor's scope.
//!
//! Time: O(the binders written), a hole for each.

use luminus_checker::Wrong;
use luminus_rules::{Acting, Array, Feature, Refusal, Rules, Within, waits};

use luminus_terms::{Kind, Kinded, Member, Target, Term};

use crate::Elaborating;
use crate::forms::{At, at, binders, function_type_kind_hole, node_kinds, part, written};
use crate::frame::{TypeDefined, type_defined};
use crate::holes::{Elaborate, Reading, TypeOfHole};

pub struct Types;
impl Feature for Types {}

node_kinds!(Types: TypeSignature, ConstructorSignature, SelfTypeForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Types, R>,
) -> Within<'w, Elaborating<'b>, Types, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<TypeSignature, _, _, _>(type_signature)
        .perform_for::<ConstructorSignature, _, _, _>(constructor_signature)
        .perform_for::<SelfTypeForm, _, _, _>(self_type)
}

/// The `type` around the node of `at`.
fn around<'b>(at: At<'b>, world: &Elaborating<'_>) -> Result<TypeDefined<'b>, Refusal> {
    type_defined(at.statement).ok_or_else(|| at.fault(world, Wrong::Malformed))
}

#[waits]
pub(crate) fn type_signature<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let written = world.world.growing();
    let at = at(action, world).await?;
    let defined = around(at, world)?;
    let nodes = Array::of(defined.binders(), world);
    let sort = written.sort(defined.class, crate::forms::mentions::written_at(at));
    if nodes.is_empty() {
        return crate::forms::written(at, sort, acting, world).await;
    }
    let (binders, _, _) = binders((at, acting), nodes, (at.scope, at.locals), world).await?;
    let kind = function_type_kind_hole((at, acting), world).await?;
    let term = written.function_type(Kinded::Waits(kind.hole()), binders.read(world), sort);
    crate::forms::functions::kind_found((at.scope, term, kind), world).await?;
    crate::forms::written(at, term, acting, world).await
}

#[waits]
pub(crate) fn constructor_signature<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = constructor_written(at, acting, world).await?;
    written(at, term, acting, world).await
}

/// The type a constructor declares.
#[waits]
fn constructor_written<'w, 'b>(
    at: At<'b>,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let written = world.world.growing();
    let defined = around(at, world)?;
    let parameters = defined.binders().take(defined.parameters as usize);
    let parameters = Array::of(parameters, world);
    let declared = at.statement.constructor(at.node);
    let count = parameters.len();
    let nodes = parameters.extended(declared.fields.into_iter().flatten(), world);
    let (binders, scope, locals) =
        binders((at, acting), nodes, (at.scope, at.locals), world).await?;
    let depth = world.locals(locals).len() as u32;
    let result = match declared.result {
        Some(result) => {
            part(
                (at, acting),
                (result, Reading::Value),
                (scope, locals, TypeOfHole::None),
                world,
            )
            .await?
            .1
        }
        None => self_at(world, at, count as u32, depth)?,
    };
    if binders.is_empty() {
        return Ok(result);
    }
    // A constructor runs: its kind is no search, and finding one would
    // read the class of its former, which reads this constructor.
    Ok(written.function_type(Kind::Runs, binders.read(world), result))
}

#[waits]
pub(crate) fn self_type<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let parameters = around(at, world)?.parameters;
    let depth = world.locals(at.locals).len() as u32;
    let term = self_at(world, at, parameters, depth)?;
    written(at, term, acting, world).await
}

/// `Self` written under `depth` binders of a constructor's scope: the
/// former of `at`'s statement applied to the first `parameters` of them.
fn self_at(
    world: &Elaborating<'_>,
    at: At<'_>,
    parameters: u32,
    depth: u32,
) -> Result<Term, Refusal> {
    let written = world.world.growing();
    let former: Member = world
        .syntax
        .frame
        .named(at.index)
        .ok_or_else(|| at.fault(world, Wrong::Malformed))?;
    let mention = written.mention_at(Target::Own(former), None);
    if parameters == 0 {
        return Ok(mention);
    }
    let arguments = (0..parameters)
        .map(|level| written.variable(depth, depth - 1 - level))
        .collect::<Result<Vec<Term>, _>>()
        .map_err(|_| at.fault(world, Wrong::Malformed))?;
    Ok(written.application(mention, &arguments))
}
