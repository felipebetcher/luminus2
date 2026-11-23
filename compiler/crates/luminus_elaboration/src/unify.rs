//! Unification (`scratchpad/kernel-on-machine/design.md`, The rule for
//! `Unify`): the rule for `Unify`, the rule for `Prune`, and the equation
//! of two values of one hole.
//!
//! - **`Unify`.** The pair comes as the comparison met it, each side as
//!   it stands. The checker reads it at its weak heads and says what to
//!   do (`luminus_checker::unification`): a pattern `?a(x̄) = v` is solved
//!   by the inversion of `x̄` and one walk of `v` as it stands, so a
//!   mention stays a mention (`rename`); of two
//!   holes the one whose scope is deeper is solved. This rule tells the
//!   hole, and is the one rule that tells a hole a term: a solution that
//!   is another hole of the solved hole's scope is told as that hole. A
//!   solution with a spine is a function over the spine's binders, of the
//!   kind of the solved hole's type, read with `Final`.
//! - **What waits.** A pair no rule fits names each hole that may
//!   unblock it. It requires `Again` once for each: a requirement that
//!   waits on its hole with `Final` and reads the pair again with that
//!   hole, and every hole waited on before it, read through: a set,
//!   kept in the order of the holes' names. Where both sides then have a
//!   head, they are compared as they then read. What the later ones tell
//!   the store already holds, and a pair told again changes nothing. The
//!   engine needs nothing more.
//! - **A conflict** is placed at the flexible hole's node: no rule sees
//!   it, so the hole it would have solved is where it is said.
//! - **`Prune`.** A hole met with variables the inversion lacks: a hole
//!   is made over the variables it keeps, of the pruned hole's type
//!   renamed over them (`luminus_checker::pruned_scope`), and the pruned
//!   hole told the new one by that renaming, under a function for its
//!   spine where it is pruned with one. Renamings only, as the
//!   elaboration-zoo prunes. The memory keeps no run that made a hole,
//!   nor any run around one, so a `Prune` asked in another space runs
//!   there: it makes its hole and tells the pruned one there too.
//! - **`Equate`**, the language's `Equation`, an action the engine posts
//!   where two values meet at a hole: two values of one hole, at
//!   its one scope, are the same value (`luminus_checker::same_solutions`).
//!
//! Time: each `Unify` O(the nodes written, and the values read to write
//! them), once more for each hole it waits on that is told, and so on
//! for what that reading waits on; each `Prune`
//! O(the variables kept, each an inversion and a rename of its type).

use luminus_checker::{
    Prune, Solution, Solved, Unification, Unify, Wrong, pruned_scope, same_solutions, unification,
    unify_rigid,
};
use luminus_rules::{
    Action, Cell, Equation, FactRef, Question, Refusal, Shape, Value as RuleValue, ValueId, fill,
    final_value, indices, require, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Binder, Form, Term};

use crate::Elaborating;
use crate::holes::{Hole, Stands, TypeOfHole, entry as entry_of, made};

/// That two values told to one hole are one: the language's equation. The
/// hole names where it stands, so a conflict in it is placed at the hole's
/// node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Equate(pub(crate) Handle<(Cell, Solved, Solved)>);

impl RuleValue for Equate {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Equate {
        Equate(Handle::of(id))
    }
}

impl Action for Equate {}

impl<'b> Equation<Elaborating<'b>> for Equate {
    fn equating(hole: Cell, first: ValueId, second: ValueId, world: &Elaborating<'b>) -> Equate {
        Equate(
            world
                .equations
                .intern((hole, Solved::of(first), Solved::of(second))),
        )
    }
    fn hole(hole: Cell, world: &Elaborating<'b>) -> ValueId {
        world.world.solved(Solution::Hole(hole)).id()
    }
    fn shape(value: ValueId, world: &Elaborating<'b>, parts: &mut Vec<ValueId>) -> Shape {
        world.world.solution_shape(Solved::of(value), parts)
    }
}

#[waits]
pub(crate) fn equate<'w, 'b>(question: Equate, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    let (_, first, second) = *world.equations.get(question.0);
    same_solutions((first, second), &world.world).await
}

/// That the pair of a `Unify` is one, read again once `waits_on` is told,
/// with the holes `told` read through, `waits_on` among them, in the order
/// of their names: what a pair no rule fits requires, once for each hole
/// that may unblock it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Again(Handle<(Unify, Cell, Box<[Cell]>)>);

impl RuleValue for Again {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Again {
        Again(Handle::of(id))
    }
}

impl Question for Again {
    type Answer = ();
    const REQUIRED: bool = true;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

#[waits]
pub(crate) fn unify<'w, 'b>(question: Unify, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    unified(question, &[], world).await
}

#[waits]
pub(crate) fn again<'w, 'b>(question: Again, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    let (unify, waits_on, told) = world.agains.get(question.0);
    final_value::<Solved>(FactRef::Made(*waits_on)).await;
    unified(*unify, told, world).await
}

/// The rule for `Unify` on `question`, the holes `told` read through.
#[waits]
fn unified<'w, 'b>(
    question: Unify,
    told: &'w [Cell],
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    match unification(question, told, checker).await? {
        Unification::Same => Ok(()),
        // Both sides have a head once the holes waited on are read
        // through: the first of them was the flexible one.
        Unification::Rigid(left, right) => {
            let flexible = match told.first() {
                Some(&first) => described(first, world).await,
                None => None,
            };
            unify_rigid(question, (left, right), checker)
                .await
                .map_err(|refused| placed(flexible, refused, world))
        }
        Unification::Kind { hole, kind } => {
            fill(hole, checker.solved(Solution::Kind(kind))).await;
            Ok(())
        }
        Unification::Solve { hole, spine, body } => {
            let flexible = described(hole, world).await;
            let Some((_, entry)) = flexible else {
                return Err(conflict(question, None, world));
            };
            let type_ = match spine {
                0 => None,
                _ => Some(type_told(entry.type_, world).await?),
            };
            let other = match checker.growing().form(body) {
                Form::Unknown { unknown, .. } => entry_of(unknown, world).await,
                _ => None,
            };
            let solution = solution_of((entry, other), (spine, type_, body), world)
                .ok_or_else(|| conflict(question, flexible, world))?;
            fill(hole, checker.solved(solution)).await;
            Ok(())
        }
        Unification::Waits(holes) => {
            for index in indices(0..holes.read(checker).len()) {
                let waits_on = holes.read(checker)[index];
                let again = {
                    let mut more = told.to_vec();
                    if !more.contains(&waits_on) {
                        more.push(waits_on);
                    }
                    // The holes read through are a set: kept in one
                    // order, a set reached by two orders of telling
                    // is one `Again`, read once.
                    more.sort_by_key(|cell| cell.index());
                    Again(world.agains.intern((question, waits_on, more.into())))
                };
                require(again, &[], ()).await;
            }
            Ok(())
        }
        Unification::Conflict { hole } => {
            let flexible = described(hole, world).await;
            Err(conflict(question, flexible, world))
        }
    }
}

/// `hole`, with what its maker said it is, where it is a hole the space
/// sees.
#[waits]
fn described<'w, 'b>(hole: Cell, world: &'w Elaborating<'b>) -> Option<(Cell, Hole)> {
    Some((hole, entry_of(hole, world).await?))
}

/// The refusal of a pair that cannot be one: a conflict placed at its
/// flexible hole's node (`placed`).
fn conflict(question: Unify, flexible: Option<(Cell, Hole)>, world: &Elaborating<'_>) -> Refusal {
    let checker = &world.world;
    let (left, right) = checker.unified_sides(question);
    let refused = checker.member_fault(
        checker.unify_member(question),
        Wrong::Mismatch {
            found: Some(left),
            expected: right,
        },
    );
    placed(flexible, refused, world)
}

/// `refused`, a fault placed at no term, placed at the mention of
/// `flexible`, where it is a hole with an entry: a conflict of `Unify` is
/// no rule's to see, so the hole it solves is where it is placed.
fn placed(flexible: Option<(Cell, Hole)>, refused: Refusal, world: &Elaborating<'_>) -> Refusal {
    let checker = &world.world;
    let (Some(fault), Some((hole, entry))) = (checker.fault_of(refused), flexible) else {
        return refused;
    };
    match fault.written_term().is_some() || fault.member.is_none() {
        true => refused,
        false => checker.hole_fault(hole, entry.scope, fault.wrong),
    }
}

/// The type a hole is told, read with `Final`: a term at its scope.
#[waits]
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

/// What a hole, `entry` what it is, is told: another hole of its scope
/// where the solution is that hole, `other` what it is, mentioned in
/// place, else the term at its scope; under a function over the `spine`
/// binders of its type, `type_`, where it has a spine.
fn solution_of(
    (entry, other): (Hole, Option<Hole>),
    (spine, type_, body): (u32, Option<Term>, Term),
    world: &Elaborating<'_>,
) -> Option<Solution> {
    let checker = &world.world;
    let written = checker.growing();
    let term = match type_ {
        None => {
            if let Form::Unknown { unknown, renaming } = written.form(body) {
                let other = other?;
                let identity = renaming
                    .iter()
                    .enumerate()
                    .all(|(level, index)| index == renaming.len() - 1 - level as u32);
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

#[waits]
pub(crate) fn prune<'w, 'b>(question: Prune, world: &'w Elaborating<'b>) -> Result<Cell, Refusal> {
    let checker = &world.world;
    let pruned = checker.pruning(question).hole;
    let Some(entry) = entry_of(pruned, world).await else {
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
    if let (Some(type_hole), Some(kept_type)) = (
        entry_of(new, world).await.and_then(|new| new.type_),
        kept_type,
    ) {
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
