//! Unification (`scratchpad/kernel-on-machine/design.md`, `Unify`): the
//! function that performs `Unify`, and the equation of two values of one
//! hole.
//!
//! - **`Unify`** is a loop. The pair is read at its weak heads, through
//!   the checker's reader, on the store as it is: each hole read as it is
//!   (`luminus_rules::as_it_is`), the told ones read through, which says
//!   what to do (`rename.rs`, `unification`), and the function does it:
//!   - the two are one: done;
//!   - a function type whose kind waits on a hole, against one with a
//!     kind: the hole is told the kind, and the pair read again, so its
//!     binders and its result are compared too;
//!   - a pattern `?a(x̄) = v`: `?a` is filled with the inversion of `x̄`
//!     over `v` as it stands, so a mention stays a mention (`rename`);
//!     where the pair was met by `fits`, each level where `fits` allows
//!     more than `same` is written at a site of the hole's own, the most
//!     general solution, and the pair is read again with `?a` filled, which
//!     compares it as `fits` does and tells what that needs of the levels;
//!   - a hole met with variables the inversion lacks, or one hole met
//!     with two spines, is pruned: a hole is made over the variables it
//!     keeps, the pruned one filled with it, and the pair read again;
//!   - both sides have a head: compared again in the action's mode, and
//!     a `Unify` posted for each pair of parts met at a hole;
//!   - no rule fits until one of some holes is filled: the rule waits on
//!     any of them (`any_filled`), and reads the pair again;
//!   - the pair cannot be one: a conflict.
//!
//!   A conflict of the pair stands at the node of the hole at the head of
//!   one of its sides as its comparison met it, the first in the source:
//!   that pair is the action's value, the same in every order, where the
//!   holes read through before the conflict was met are not.
//!
//!   A hole that stands for a node is decided by its node's form alone:
//!   where it is the one to solve or to prune, the pair waits on it, and
//!   is read again once the form has written it, so what a node is never
//!   follows which of its form and an equation came first.
//!
//!   Of two holes the one whose scope is deeper is solved. A solution that
//!   is another hole of the solved hole's scope is told as that hole. A
//!   solution with a spine is a function over the spine's binders, of the
//!   kind of the solved hole's type, read with `Final`.
//! - **Why a read of a hole as it is gives one answer in every order.**
//!   The rule is the one that reads a hole's absence in propagation
//!   (`scratchpad/kernel-on-machine/design.md`, Instants), so it declares
//!   it (`ReadsAbsence`), and the engine hands it, and no other rule, what
//!   makes the read (`Absence`). Which hole woke it does not show in what
//!   it does: it reads the pair again whole, and takes only steps every
//!   later filling keeps (`rename.rs`). Three more things make the stable
//!   store one:
//!   - each hole at a head of the pair as met is read once in a reading,
//!     and the reading decided by that read: two reads of one hole in one
//!     reading may see two states;
//!   - a side as met at a hole already told is solved all the same, where
//!     it has a solution, so its value joins those the hole settles from
//!     (`Equate`); read through, it would join none, and whether it was
//!     told first follows the order. Those its node's form decides, and
//!     those the run filled, are read through.
//! - **`Equate`**, the language's `Equation`, an action the engine posts
//!   where two values meet at a hole: two values of one hole, at its one
//!   scope, are the same value (`luminus_checker::same_solutions`, which
//!   requires `Converts`).
//!
//! Time: each reading O(the nodes written, and the values read to write
//! them); one reading more for each prune, and for each wait on a set of
//! holes, which a filling of any of them ends; each prune O(the variables kept, each an inversion and
//! a rename of its type).

use luminus_checker::{Comparison, Solution, Solved, Unify, Wrong, same_solutions, unify_rigid};
use luminus_rules::{
    Absence, Acting, Action, Array, Cell, Equation, FactRef, ReadsAbsence, Refusal, Shape,
    Value as RuleValue, ValueId, any_filled, attempt, fill, final_value, indices, post, region,
    waits,
};
use luminus_structures::Handle;
use luminus_terms::{Binder, Form, Term};
use std::cmp::Ordering;

use crate::Elaborating;
use crate::holes::{Hole, Stands, TypeOfHole, entry as entry_of, made_under};
use crate::rename::{Prune, Unification, heads_as_met, pruned_scope, unification};

/// That two values told to one hole are one: the language's equation, the
/// two in the order of solutions (`order.rs`), so the pair is one action
/// however it was met. A conflict in it stands at the hole the engine met
/// the pair at that comes first (`faults.rs`, `Met::Unequal`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Equate(pub(crate) Handle<(Solved, Solved)>);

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
    fn equating(first: ValueId, second: ValueId, world: &Elaborating<'b>) -> Equate {
        Equate(
            world
                .equations
                .intern((Solved::of(first), Solved::of(second))),
        )
    }
    fn hole(hole: Cell, world: &Elaborating<'b>) -> ValueId {
        world.world.solved(Solution::Hole(hole)).id()
    }
    fn shape(value: ValueId, world: &Elaborating<'b>, parts: &mut Vec<ValueId>) -> Shape {
        world.world.solution_shape(Solved::of(value), parts)
    }
    /// The order of solutions by what they hold (`order.rs`).
    fn order(
        first: ValueId,
        second: ValueId,
        world: &Elaborating<'b>,
        described: &dyn Fn(Cell) -> Option<ValueId>,
    ) -> Ordering {
        crate::order::solutions(
            Solved::of(first),
            Solved::of(second),
            crate::order::Ordered { world, described },
        )
    }
    /// The order of runs (`runs.rs`).
    fn order_of_runs(
        first: luminus_rules::ActionOnView<'_>,
        second: luminus_rules::ActionOnView<'_>,
        world: &Elaborating<'b>,
        described: &dyn Fn(Cell) -> Option<ValueId>,
    ) -> Ordering {
        crate::runs::runs(first, second, crate::order::Ordered { world, described })
    }
}

#[waits]
pub(crate) fn equate<'w, 'b>(
    action: Equate,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let (first, second) = *world.equations.get(action.0);
    same_solutions((first, second), &world.world).await
}

#[waits]
pub(crate) fn unify<'w, 'b>(
    action: Unify,
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    unified((action, false), absence, world).await
}

/// That a pair a branch taught, read under a refinement its flexible
/// hole's scope lacks, decides the hole where nothing else did: an action
/// of the last stage, which solves it so in a trial, given up where the
/// hole was decided otherwise (`Unification::Taught`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Taught(pub(crate) Unify);

impl RuleValue for Taught {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Taught {
        Taught(Unify::of(id))
    }
}

impl Action for Taught {
    fn stage(self) -> luminus_rules::Stage {
        crate::forms::entries::DEFAULT
    }
}

/// The rule for `Unify`, in a trial: it reads holes as they are as
/// `Unify` does.
impl ReadsAbsence for Taught {}

#[waits]
pub(crate) fn taught<'w, 'b>(
    action: Taught,
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let _ = attempt(absence.acting(), unified((action.0, true), absence, world)).await;
    Ok(())
}

/// The rule for `Unify`, `taught` where a pair read under a refinement the
/// flexible hole's scope lacks may solve it: a loop that reads the pair on
/// the store as it is, takes one step, and reads again.
#[waits]
fn unified<'w, 'b>(
    (question, taught): (Unify, bool),
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let acting = absence.acting();
    // The holes at the heads of the pair that are read through once told,
    // never solved again: those their node's form decides, and those this
    // run filled.
    let mut read_through = decided_heads(question, world).await;
    loop {
        let said = unification(
            question,
            (absence, taught, read_through.read(checker)),
            world,
        );
        match said.await? {
            Unification::Same => return Ok(()),
            Unification::Rigid(left, right) => {
                return match unify_rigid(question, (left, right), checker).await {
                    Ok(()) => Ok(()),
                    Err(refused) => Err(placed(met_at(question, world).await, refused, world)),
                };
            }
            // The kind is one part of the pair: the rest is compared once
            // it is read through.
            // A kind the language's rule finds is waited on, as a hole its
            // node's form decides.
            Unification::Kind { hole, kind } => {
                if described(hole, world)
                    .await
                    .is_some_and(|(_, entry)| world.decided_by_its_rule(entry.stands))
                {
                    waited(Array::of([hole], checker), world).await;
                    continue;
                }
                fill(acting, hole, checker.solved(Solution::Kind(kind))).await;
                read_through = read_through.with(hole, checker);
            }
            Unification::Solve { hole, spine, body } => {
                let Some((_, entry)) = described(hole, world).await else {
                    return Err(conflict(question, met_at(question, world).await, world));
                };
                // A hole its node's form decides is waited on, and read
                // through once the form has written it.
                if world.decided_by_its_rule(entry.stands) {
                    waited(Array::of([hole], checker), world).await;
                    continue;
                }
                let type_ = match spine {
                    0 => None,
                    _ => Some(type_told((question, entry.type_), world).await?),
                };
                let other = match checker.growing().form(body) {
                    Form::Unknown { unknown, .. } => entry_of(unknown, world).await,
                    _ => None,
                };
                let Some(solution) = solution_of((entry, other), (spine, type_, body), world)
                else {
                    return Err(conflict(question, met_at(question, world).await, world));
                };
                fill(acting, hole, checker.solved(solution)).await;
                read_through = read_through.with(hole, checker);
                // Told at levels of its own, the solution is read again to
                // fit as the pair asked. A hole told another hole of its
                // scope is that hole, and the pair is one: no level of its
                // own was written, and the hole reads as the open one it
                // leads to.
                if checker.unify_comparison(question) != Comparison::Fits
                    || matches!(solution, Solution::Hole(_))
                {
                    return Ok(());
                }
            }
            Unification::Prune { prune, flexible } => {
                if !pruned((question, prune), absence, world).await? {
                    // No hole can be made over the variables kept until
                    // one of the two is told.
                    let pruned = world.pruning(prune).hole();
                    let holes = Array::of([pruned], checker);
                    let holes = match flexible != pruned {
                        true => holes.with(flexible, checker),
                        false => holes,
                    };
                    waited(holes, world).await;
                }
            }
            // In the trial of what a branch taught, each hole met is read
            // once told, and the pair again.
            Unification::Waits(holes) if taught => {
                for index in indices(0..holes.read(checker).len()) {
                    let waits_on = holes.read(checker)[index];
                    final_value::<Solved>(FactRef::Made(waits_on)).await;
                }
            }
            Unification::Waits(holes) => waited(holes, world).await,
            Unification::Conflict => {
                return Err(conflict(question, met_at(question, world).await, world));
            }
            // What a branch taught waits on the hole, and decides it last.
            Unification::Taught { hole } => {
                post(Taught(question)).await;
                waited(Array::of([hole], checker), world).await;
            }
            // A solution the store cannot write yet is a form not built,
            // counted apart, and no fault of the program.
            Unification::Unwritten(form) => {
                let member = checker.unify_member(question);
                let refused = checker.member_fault(member, Wrong::Unwritten(form));
                return Err(placed(met_at(question, world).await, refused, world));
            }
        }
    }
}

/// Goes on once any of `holes` is filled, which the pair is then read
/// again with, on the store as it is (Agda's `UnblockOnAny`): one wait for
/// the set, and one reading again for each hole of it filled.
#[waits]
fn waited<'w, 'b>(holes: Array<Cell>, world: &'w Elaborating<'b>) {
    let region = region().await;
    let holes = region.freeze(
        &holes
            .read(&world.world)
            .iter()
            .filter_map(|cell| cell.hole())
            .collect::<Vec<luminus_rules::Hole>>(),
    );
    let [first, others @ ..] = holes else {
        unreachable!("a pair no rule fits waits on its flexible hole at least");
    };
    any_filled(*first, others).await;
}

/// The holes at the heads of the pair `question` as met that their node's
/// form decides, read through once told.
#[waits]
fn decided_heads<'w, 'b>(question: Unify, world: &'w Elaborating<'b>) -> Array<Cell> {
    let mut decided = Array::new();
    for head in heads_as_met(question, world) {
        let Some(hole) = head else { continue };
        if described(hole, world)
            .await
            .is_some_and(|(_, entry)| world.decided_by_its_rule(entry.stands))
        {
            decided = decided.with(hole, &world.world);
        }
    }
    decided
}

/// Where a conflict of the pair `question` stands, read once one is met:
/// of the holes at the heads of its two sides as its comparison met them,
/// the one whose node comes first in the source. That pair is the
/// action's value, the same in every order; what was told before the
/// conflict was met is not.
#[waits]
fn met_at<'w, 'b>(question: Unify, world: &'w Elaborating<'b>) -> Option<(Cell, Hole)> {
    let at = |(_, entry): &(Cell, Hole)| {
        world
            .made_at(entry.stands)
            .1
            .map_or((u32::MAX, u32::MAX), |place| (place.statement, place.node))
    };
    let mut flexible: Option<(Cell, Hole)> = None;
    for head in heads_as_met(question, world) {
        let Some(hole) = head else { continue };
        if let Some(found) = described(hole, world).await
            && flexible.is_none_or(|least| at(&found) < at(&least))
        {
            flexible = Some(found);
        }
    }
    flexible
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

/// `refused`, placed at the node `flexible` stands for, or was made at,
/// where nothing inside placed it: a conflict of `Unify` is no rule's to
/// see, so the hole it solves is where it is said, while the hole lives.
fn placed(flexible: Option<(Cell, Hole)>, refused: Refusal, world: &Elaborating<'_>) -> Refusal {
    match flexible.and_then(|(_, entry)| world.made_at(entry.stands).1) {
        Some(place) => world.world.placed_at_node(refused, place),
        None => refused,
    }
}

/// The type a hole is told, read with `Final`: a term at its scope.
#[waits]
fn type_told<'w, 'b>(
    (question, type_): (Unify, Option<Cell>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let malformed = move || checker.member_fault(checker.unify_member(question), Wrong::Malformed);
    let Some(type_) = type_ else {
        return Err(malformed());
    };
    let solved = final_value::<Solved>(FactRef::Made(type_)).await;
    match checker.solution(solved) {
        Solution::Scoped(term, _) => Ok(term),
        _ => Err(malformed()),
    }
}

/// What a hole, `entry` what it is, is told: another hole of its scope
/// where the solution is that hole, `other` what it is, mentioned in
/// place and decided by unification, else the term at its scope; under a function over the `spine`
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
                // Two holes told as one are one class, whose value either's
                // solution gives; a hole its form decides is never one of
                // them, so another hole is told its mention, a term.
                if other.scope == entry.scope
                    && identity
                    && !world.decided_by_its_rule(other.stands)
                {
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

/// The hole `prune` prunes, a prune `question` met, filled with a hole
/// made over the variables it keeps (`rename.rs`, `pruned_scope`),
/// mentioned by them, under a function over its spine where the spine is
/// pruned with it. Renamings only, as the elaboration-zoo prunes. Whether
/// it was pruned: not where no hole can be made over the variables kept.
#[waits]
fn pruned<'w, 'b>(
    (question, prune): (Unify, Prune),
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Result<bool, Refusal> {
    let checker = &world.world;
    let acting = absence.acting();
    let malformed = move || checker.member_fault(checker.unify_member(question), Wrong::Malformed);
    let hole = world.pruning(prune).hole();
    let Some(entry) = entry_of(hole, world).await else {
        return Err(malformed());
    };
    // A hole its node's form decides is not pruned: the pair waits on it.
    if world.decided_by_its_rule(entry.stands) {
        return Ok(false);
    }
    // The pruned hole's type, as told.
    let type_ = match entry.type_ {
        Some(type_) => match checker.solution(final_value::<Solved>(FactRef::Made(type_)).await) {
            Solution::Scoped(term, _) => Some(term),
            _ => return Err(malformed()),
        },
        None => None,
    };
    let Some((scope, kept_type)) =
        pruned_scope((prune, absence), (entry.scope, type_), world).await?
    else {
        return Ok(false);
    };
    let typed = match kept_type {
        Some(_) => TypeOfHole::Made,
        None => TypeOfHole::None,
    };
    let pruned_from = Stands::PrunedFrom(world.stands.intern(entry.stands));
    // Pruning writes the refinements of the scope again over the variables
    // it keeps: the hole is made under its origin's.
    let new = made_under(acting, pruned_from, (scope, typed, entry.under), world).await?;
    if let (Some(type_hole), Some(kept_type)) = (
        entry_of(new, world).await.and_then(|new| new.type_),
        kept_type,
    ) {
        fill(
            acting,
            type_hole,
            checker.solved(Solution::Scoped(kept_type, scope)),
        )
        .await;
    }
    let Some(told) = told_pruned(prune, new, type_, world) else {
        return Err(malformed());
    };
    fill(
        acting,
        hole,
        checker.solved(Solution::Scoped(told, entry.scope)),
    )
    .await;
    Ok(true)
}

/// What the pruned hole is told: the new hole mentioned by the variables
/// kept, under a function over its spine where the spine is pruned, of
/// the binders and the kind of its type.
fn told_pruned(
    prune: Prune,
    new: Cell,
    type_: Option<Term>,
    world: &Elaborating<'_>,
) -> Option<Term> {
    let checker = &world.world;
    let written = checker.growing();
    let pruning = world.pruning(prune);
    let depth = (pruning.scope().len() + pruning.spine().len()) as u32;
    let indices: Vec<u32> = pruning
        .scope()
        .iter()
        .chain(pruning.spine())
        .enumerate()
        .filter(|&(_, &kept)| kept)
        .map(|(level, _)| depth - 1 - level as u32)
        .collect();
    let mention = written.unknown(depth, new, &indices).ok()?;
    match pruning.spine().len() {
        0 => Some(mention),
        spine => function_over(type_?, spine as u32, mention, world),
    }
}
