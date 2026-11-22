//! Unification (`scratchpad/kernel-on-machine/design.md`, The rule for
//! `Unify`): the rule for `Unify`, the rule for `Prune`, and the equation
//! of two values of one hole.
//!
//! - **`Unify`.** The checker reads the pair at its weak heads and says
//!   what to do (`luminus_checker::unification`): a pattern `?a(x̄) = v` is
//!   solved by the inversion of `x̄` and one walk of `v` (`rename`); of two
//!   holes the one whose scope is deeper is solved. This rule tells the
//!   hole, and is the one rule that tells a hole a term: a solution that
//!   is another hole of the solved hole's scope is told as that hole. A
//!   solution with a spine is a function over the spine's binders, of the
//!   kind of the solved hole's type, read with `Final`. What blocks a
//!   pattern is waited on with `Final`, in order, and the pair read again.
//! - **`Prune`.** A hole met with variables the inversion lacks: a hole
//!   is made over the variables it keeps, of the pruned hole's type
//!   renamed over them (`luminus_checker::pruned_scope`), and the pruned
//!   hole told the new one by that renaming, under a function for its
//!   spine where it is pruned with one. Renamings only, as the
//!   elaboration-zoo prunes.
//! - **`Equate`**, the language's `Equation`: two values of one hole, at
//!   its one scope, are the same value (`luminus_checker::same_solutions`).
//!
//! Time: each `Unify` O(the nodes written, and the values read to write
//! them), once more each time a hole it waits on is told; each `Prune`
//! O(the variables kept, each an inversion and a rename of its type).

use luminus_checker::{
    Prune, Solution, Solved, Unification, Unify, Wrong, pruned_scope, same_solutions, unification,
    unify_rigid,
};
use luminus_rules::{
    Cell, Equation, FactRef, Question, Refusal, Shape, Value as RuleValue, ValueId, fill,
    final_value, indices, rule,
};
use luminus_terms::{Binder, Form, Term};

use crate::Elaborating;
use crate::holes::{Stands, TypeOfHole, made};

/// That two values told to one hole are one: the language's equation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Equate(pub Solved, pub Solved);

impl RuleValue for Equate {
    fn id(self) -> ValueId {
        (self.0, self.1).id()
    }
    fn of(id: ValueId) -> Equate {
        let (first, second) = <(Solved, Solved)>::of(id);
        Equate(first, second)
    }
}

impl Question for Equate {
    type Answer = ();
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl<'b> Equation<Elaborating<'b>> for Equate {
    fn equating(first: ValueId, second: ValueId) -> Equate {
        Equate(Solved::of(first), Solved::of(second))
    }
    fn hole(hole: Cell, world: &Elaborating<'b>) -> ValueId {
        world.world.solved(Solution::Hole(hole)).id()
    }
    fn shape(value: ValueId, world: &Elaborating<'b>, parts: &mut Vec<ValueId>) -> Shape {
        world.world.solution_shape(Solved::of(value), parts)
    }
}

#[rule]
pub(crate) fn equate<'w, 'b>(question: Equate, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    same_solutions((question.0, question.1), &world.world).await
}

#[rule]
pub(crate) fn unify<'w, 'b>(question: Unify, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    let checker = &world.world;
    loop {
        match unification(question, checker).await? {
            Unification::Same => return Ok(()),
            Unification::Again => {}
            Unification::Rigid => return unify_rigid(question, checker).await,
            Unification::Kind { hole, kind } => {
                fill(hole, checker.solved(Solution::Kind(kind))).await;
                return Ok(());
            }
            Unification::Solve { hole, spine, body } => {
                let entry = world.hole(hole).ok_or_else(|| conflict(question, world))?;
                let type_ = match spine {
                    0 => None,
                    _ => Some(type_told(entry.type_, world).await?),
                };
                let solution = solution_of(hole, (spine, type_, body), world)
                    .ok_or_else(|| conflict(question, world))?;
                fill(hole, checker.solved(solution)).await;
                return Ok(());
            }
            Unification::Waits(holes) => {
                for index in indices(0..holes.read(checker).len()) {
                    let hole = holes.read(checker)[index];
                    final_value::<Solved>(FactRef::Made(hole)).await;
                }
            }
            Unification::Conflict { .. } => return Err(conflict(question, world)),
        }
    }
}

/// The refusal of a pair that cannot be one: a conflict of the member
/// whose question compared it.
fn conflict(question: Unify, world: &Elaborating<'_>) -> Refusal {
    let checker = &world.world;
    let (left, right) = checker.unified_sides(question);
    checker.member_fault(
        checker.unify_member(question),
        Wrong::Mismatch {
            found: Some(left),
            expected: right,
        },
    )
}

/// The type a hole is told, read with `Final`: a term at its scope.
#[rule]
fn type_told<'w, 'b>(type_: Option<Cell>, world: &'w Elaborating<'b>) -> Result<Term, Refusal> {
    let checker = &world.world;
    let Some(type_) = type_ else {
        return Err(checker.block_refusal(Wrong::Malformed));
    };
    let solved = final_value::<Solved>(FactRef::Made(type_)).await;
    match checker.solution(solved) {
        Solution::Scoped(term, _) => Ok(term),
        _ => Err(checker.block_refusal(Wrong::Malformed)),
    }
}

/// What `hole` is told: another hole of its scope where the solution is
/// that hole mentioned in place, else the term at its scope; under a
/// function over the `spine` binders of its type, `type_`, where it has a
/// spine.
fn solution_of(
    hole: Cell,
    (spine, type_, body): (u32, Option<Term>, Term),
    world: &Elaborating<'_>,
) -> Option<Solution> {
    let checker = &world.world;
    let written = checker.growing();
    let entry = world.hole(hole)?;
    let term = match type_ {
        None => {
            if let Form::Unknown { unknown, renaming } = written.form(body) {
                let other = world.hole(unknown)?;
                let identity = renaming
                    .iter()
                    .enumerate()
                    .all(|(level, index)| index == renaming.len() as u32 - 1 - level as u32);
                if other.scope == entry.scope && identity {
                    return Some(Solution::Hole(unknown));
                }
            }
            body
        }
        Some(type_) => function_over(type_, spine, body, world)?,
    };
    Some(Solution::Scoped(term, entry.scope))
}

/// A function over the first `spine` binders of the function type
/// `type_`, of its kind, whose body is `body`.
fn function_over(type_: Term, spine: u32, body: Term, world: &Elaborating<'_>) -> Option<Term> {
    let written = world.world.growing();
    let Form::FunctionType { kind, binders, .. } = written.form(type_) else {
        return None;
    };
    if binders.len() != spine as usize {
        return None;
    }
    let binders: Vec<Binder> = (0..binders.len()).map(|index| binders.get(index)).collect();
    Some(written.function(kind, &binders, body))
}

#[rule]
pub(crate) fn prune<'w, 'b>(question: Prune, world: &'w Elaborating<'b>) -> Result<Cell, Refusal> {
    let checker = &world.world;
    let pruned = checker.pruning(question).hole;
    let Some(entry) = world.hole(pruned) else {
        return Err(checker.block_refusal(Wrong::Malformed));
    };
    // The pruned hole's type, as told.
    let type_ = match entry.type_ {
        Some(type_) => match checker.solution(final_value::<Solved>(FactRef::Made(type_)).await) {
            Solution::Scoped(term, _) => Some(term),
            _ => return Err(checker.block_refusal(Wrong::Malformed)),
        },
        None => None,
    };
    let (scope, kept_type) = pruned_scope(question, (entry.scope, type_), checker)
        .await?
        .ok_or_else(|| checker.block_refusal(Wrong::Malformed))?;
    let typed = match kept_type {
        Some(_) => TypeOfHole::Made,
        None => TypeOfHole::None,
    };
    let new = made(Stands::PrunedFrom(pruned), (scope, typed), world).await?;
    if let (Some(type_hole), Some(kept_type)) =
        (world.hole(new).and_then(|new| new.type_), kept_type)
    {
        fill(
            type_hole,
            checker.solved(Solution::Scoped(kept_type, scope)),
        )
        .await;
    }
    let Some(told) = told_pruned(question, new, type_, world) else {
        return Err(checker.block_refusal(Wrong::Malformed));
    };
    fill(pruned, checker.solved(Solution::Scoped(told, entry.scope))).await;
    Ok(new)
}

/// What the pruned hole is told: the new hole mentioned by the variables
/// kept, under a function over its spine where the spine is pruned, of
/// the binders and the kind of its type.
fn told_pruned(
    question: Prune,
    new: Cell,
    type_: Option<Term>,
    world: &Elaborating<'_>,
) -> Option<Term> {
    let checker = &world.world;
    let written = checker.growing();
    let pruning = checker.pruning(question);
    let depth = (pruning.scope.len() + pruning.spine.len()) as u32;
    let indices: Vec<u32> = pruning
        .scope
        .iter()
        .chain(pruning.spine.iter())
        .enumerate()
        .filter(|&(_, &kept)| kept)
        .map(|(level, _)| depth - 1 - level as u32)
        .collect();
    let mention = written.unknown(depth, new, &indices).ok()?;
    match pruning.spine.len() {
        0 => Some(mention),
        spine => function_over(type_?, spine as u32, mention, world),
    }
}
