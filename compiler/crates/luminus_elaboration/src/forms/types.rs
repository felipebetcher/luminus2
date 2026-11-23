//! A `type` read as the type of its former, a constructor read as its
//! type, and `Self` (`language/syntax.md`, Inductive types).
//!
//! - **The former's type**: `Type` where the `type` writes no parameter;
//!   else a function type over its parameters, of a kind the checker
//!   finds, to `Type`.
//! - **A constructor's type**: a function type that runs, over the
//!   former's parameters, then its fields, to its result: the one it
//!   writes, or `Self`. One of no binder is its result alone.
//! - **`Self`**: the former applied to its parameters, the first
//!   variables of the constructor's scope.
//!
//! Time: O(the binders written), a hole for each.

use luminus_checker::Wrong;
use luminus_rules::{Array, Feature, Refusal, Rules, Within, waits};
use luminus_syntax::{Expression, Node, Statement, StatementForm};
use luminus_terms::{Kind, Kinded, Member, Target, Term};

use crate::Elaborating;
use crate::forms::{At, binders, kind_hole, node_kinds, part};
use crate::holes::{NodeTerm, Reading, TypeOfHole, Written};

pub struct Types;
impl Feature for Types {}

node_kinds!(Types: TypeSignature, ConstructorSignature, SelfTypeForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Types, R>,
) -> Within<'w, Elaborating<'b>, Types, impl Rules<'w, Elaborating<'b>>> {
    feature
        .answer_for::<TypeSignature, _, _, _>(type_signature)
        .answer_for::<ConstructorSignature, _, _, _>(constructor_signature)
        .answer_for::<SelfTypeForm, _, _, _>(self_type)
}

/// The `type` a statement defines: its node and its parameters.
fn type_written(statement: Statement<'_>) -> Option<(Node, Vec<Node>)> {
    let StatementForm::Definition { value, .. } = statement.statement(statement.root()) else {
        return None;
    };
    let Expression::Type { parameters, .. } = statement.expression(value) else {
        return None;
    };
    Some((value, parameters.map(Iterator::collect).unwrap_or_default()))
}

/// Where a rule of this feature stands, and the `type` around it.
fn around<'b>(
    question: NodeTerm,
    world: &Elaborating<'b>,
) -> Result<(At<'b>, Array<Node>), Refusal> {
    let (hole, _) = world.node_asked(question);
    let at = world
        .at(hole)
        .ok_or_else(|| world.node_fault(Wrong::Malformed))?;
    let (_, parameters) =
        type_written(at.statement).ok_or_else(|| world.node_fault(Wrong::Malformed))?;
    Ok((at, Array::of(parameters, world)))
}

#[waits]
pub(crate) fn type_signature<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let written = world.world.growing();
    let (at, parameters) = around(question, world)?;
    let sort = written.sort(None, crate::forms::mentions::written_at(at));
    if parameters.is_empty() {
        return Ok(Written(sort));
    }
    let (binders, _, _) = binders(at, parameters, (at.scope, at.locals), world).await?;
    let kind = kind_hole(world).await?;
    Ok(Written(written.function_type(
        Kinded::Waits(kind),
        binders.read(world),
        sort,
    )))
}

#[waits]
pub(crate) fn constructor_signature<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let written = world.world.growing();
    let (at, parameters) = around(question, world)?;
    let declared = at.statement.constructor(at.node);
    let count = parameters.len();
    let nodes = parameters.extended(declared.fields.into_iter().flatten(), world);
    let (binders, scope, locals) = binders(at, nodes, (at.scope, at.locals), world).await?;
    let depth = world.locals(locals).len() as u32;
    let result = match declared.result {
        Some(result) => {
            part(
                at,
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
        return Ok(Written(result));
    }
    // A constructor runs: its kind is no search, and finding one would
    // read the class of its former, which reads this constructor.
    Ok(Written(written.function_type(
        Kind::Runs,
        binders.read(world),
        result,
    )))
}

#[waits]
pub(crate) fn self_type<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let (at, parameters) = around(question, world)?;
    let depth = world.locals(at.locals).len() as u32;
    Ok(Written(self_at(world, at, parameters.len() as u32, depth)?))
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
        .ok_or_else(|| world.node_fault(Wrong::Malformed))?;
    let mention = written.mention_at(Target::Own(former), None);
    if parameters == 0 {
        return Ok(mention);
    }
    let arguments = (0..parameters)
        .map(|level| written.variable(depth, depth - 1 - level))
        .collect::<Result<Vec<Term>, _>>()
        .map_err(|_| world.node_fault(Wrong::Malformed))?;
    Ok(written.application(mention, &arguments))
}
