//! Unification (`scratchpad/kernel-on-machine/design.md`, `Unify`): the
//! function that performs `Unify`, and the equation of two values of one
//! hole.
//!
//! - **`Unify`** is a loop. The pair is read at its weak heads, through
//!   the checker's reader, with the holes the action knows filled read
//!   through, which says what to do (`rename.rs`, `unification`), and the
//!   function does it:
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
//!   - no rule fits until one of some holes is filled: for each, the
//!     action is posted again with that hole among those it knows filled,
//!     and that one reads the pair once the hole is filled;
//!   - the pair cannot be one: a conflict, placed at the flexible hole's
//!     node.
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
//! - **What waits, and why each hole apart.** A pair read again must read
//!   the hole that unblocked it through; which of several is filled first
//!   follows the order of the steps, and no rule reads whether a hole is
//!   filled now. So the wait on each hole is an action of its own, which
//!   reads that hole with `Final`; posted by value, the action that knows
//!   a set of holes filled is one, whichever order it was reached in.
//! - **`Equate`**, the language's `Equation`, an action the engine posts
//!   where two values meet at a hole: two values of one hole, at its one
//!   scope, are the same value (`luminus_checker::same_solutions`, which
//!   requires `Converts`).
//!
//! Time: each reading O(the nodes written, and the values read to write
//! them); one reading more for each prune, and for each hole waited on
//! that is filled; each prune O(the variables kept, each an inversion and
//! a rename of its type).

use luminus_checker::{Comparison, Solution, Solved, Unify, Wrong, same_solutions, unify_rigid};
use luminus_rules::{
    Acting, Action, Cell, Equation, FactRef, Refusal, Shape, Value as RuleValue, ValueId, attempt,
    fill, final_value, indices, post, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Binder, Form, Kind, Kinded, Tag, Target, Term};
use std::cmp::Ordering;

use crate::Elaborating;
use crate::holes::{Hole, Stands, TypeOfHole, entry as entry_of, made_under};
use crate::rename::{Prune, Unification, pruned_scope, unification};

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
    /// The order of solutions by what they hold (`content_order`).
    fn before(first: ValueId, second: ValueId, world: &Elaborating<'b>) -> Option<bool> {
        let checker = &world.world;
        let order = content_order(
            checker.solution(Solved::of(first)),
            checker.solution(Solved::of(second)),
            world,
        );
        Some(order == Ordering::Less)
    }
}

/// The order of two solutions by what they hold, never by when they were
/// made, which a hole two solutions that convert are told is settled at
/// the least of: a kind, then a term, then another hole. Two terms are read
/// together from the root, a node's tag, a hole's last, then what it
/// holds of its own
/// (a variable's level, the member a mention names and, of two blocks,
/// the blocks by their content (`Block::content_order`), a sort's class, a
/// number, a field, a kind, an unknown's renaming), then how many parts
/// it has and each part, the first first; the first difference decides,
/// so two values that differ near the root are ordered there. What is
/// numbered by the order of the steps is passed over: which hole, which
/// site of a level, and which import a mention names among those of one
/// member. Two solutions that differ only there are ordered alike, and
/// the hole is settled at the first of them met.
///
/// Time: O(the nodes the two terms share above their first difference).
fn content_order(first: Solution, second: Solution, world: &Elaborating<'_>) -> Ordering {
    let rank = |solution: &Solution| match solution {
        Solution::Kind(_) => 0,
        Solution::Scoped(..) => 1,
        Solution::Hole(_) => 2,
    };
    match (first, second) {
        (Solution::Kind(one), Solution::Kind(other)) => kind_rank(one).cmp(&kind_rank(other)),
        (Solution::Scoped(one, _), Solution::Scoped(other, _)) => term_order(one, other, world),
        (one, other) => rank(&one).cmp(&rank(&other)),
    }
}

fn kind_rank(kind: Kind) -> u8 {
    match kind {
        Kind::Runs => 0,
        Kind::Erased => 1,
        Kind::Tracked => 2,
        Kind::Checked => 3,
    }
}

fn term_order(first: Term, second: Term, world: &Elaborating<'_>) -> Ordering {
    let written = world.world.growing();
    let mut pending = vec![(first, second)];
    while let Some((one, other)) = pending.pop() {
        if one == other {
            continue;
        }
        // A hole holds nothing of its own: a term that is one comes after
        // every term that holds something, so a hole is settled at a value
        // of its own where it has one, and two holes are never settled at
        // each other.
        let rank = |term: Term| match written.tag(term) {
            Tag::Unknown => u8::MAX,
            tag => tag as u8,
        };
        let by_tag = rank(one).cmp(&rank(other));
        if by_tag != Ordering::Equal {
            return by_tag;
        }
        let (one, other) = (written.form(one), written.form(other));
        let own = match (one, other) {
            (Form::Variable(a), Form::Variable(b)) => a.cmp(&b),
            (Form::Mention(a, _), Form::Mention(b, _)) => {
                let member = |target: Target| match target {
                    Target::Own(member) => (0, member.index()),
                    Target::Imported(import) => (1, written.imported(import).1.index()),
                };
                // Members of two blocks are ordered by the blocks' content.
                member(a).cmp(&member(b)).then_with(|| match (a, b) {
                    (Target::Imported(a), Target::Imported(b)) => {
                        luminus_terms::Block::content_order(
                            written.imported(a).0,
                            written.imported(b).0,
                        )
                    }
                    _ => Ordering::Equal,
                })
            }
            (Form::Sort(a, _), Form::Sort(b, _)) => a.cmp(&b),
            (
                Form::Number {
                    negative: a,
                    magnitude: x,
                    ..
                },
                Form::Number {
                    negative: b,
                    magnitude: y,
                    ..
                },
            ) => (a, x).cmp(&(b, y)),
            (Form::Offset { by: a, .. }, Form::Offset { by: b, .. }) => a.cmp(b),
            (Form::Projection { field: a, .. }, Form::Projection { field: b, .. })
            | (Form::Field { field: a, .. }, Form::Field { field: b, .. }) => a.cmp(&b),
            (Form::FunctionType { kind: a, .. }, Form::FunctionType { kind: b, .. })
            | (Form::Function { kind: a, .. }, Form::Function { kind: b, .. }) => {
                let rank = |kind: Kinded<_>| match kind {
                    Kinded::Is(kind) => kind_rank(kind),
                    Kinded::Waits(_) => 4,
                };
                rank(a).cmp(&rank(b))
            }
            (Form::Unknown { renaming: a, .. }, Form::Unknown { renaming: b, .. }) => {
                a.iter().cmp(b.iter())
            }
            _ => Ordering::Equal,
        };
        if own != Ordering::Equal {
            return own;
        }
        let parts = |form: Form<'_, Cell>| {
            let mut parts = Vec::new();
            form.parts(|branch| written.branch_form(branch), &mut |part, _| {
                parts.push(part)
            });
            parts
        };
        let (ones, others) = (parts(one), parts(other));
        if ones.len() != others.len() {
            return ones.len().cmp(&others.len());
        }
        pending.extend(ones.into_iter().zip(others).rev());
    }
    Ordering::Equal
}

#[waits]
pub(crate) fn equate<'w, 'b>(
    action: Equate,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let (hole, first, second) = *world.equations.get(action.0);
    let refused = match same_solutions((first, second), &world.world).await {
        Ok(()) => return Ok(()),
        Err(refused) => refused,
    };
    Err(match described(hole, world).await {
        Some(flexible) => placed(Some(flexible), refused, world),
        None => refused,
    })
}

#[waits]
pub(crate) fn unify<'w, 'b>(
    action: Unify,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    unified((action, false), acting, world).await
}

/// That a pair a branch taught, read under a refinement its flexible
/// hole's scope lacks, decides the hole where nothing else did: an action
/// of the last stage, which solves it so in a trial, given up where the
/// hole was decided otherwise (`Unification::Taught`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Taught(Unify);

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

#[waits]
pub(crate) fn taught<'w, 'b>(
    action: Taught,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let _ = attempt(acting, unified((action.0, true), acting, world)).await;
    Ok(())
}

/// The rule for `Unify`, `taught` where a pair read under a refinement the
/// flexible hole's scope lacks may solve it.
#[waits]
fn unified<'w, 'b>(
    (action, taught): (Unify, bool),
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    // Each hole the action knows filled, read once filled.
    for index in indices(0..checker.unify_filled(action).len()) {
        let filled = checker.unify_filled(action)[index];
        final_value::<Solved>(FactRef::Made(filled)).await;
    }
    let mut question = action;
    loop {
        let filled = checker.unify_filled(question);
        match unification(question, (filled, taught), world).await? {
            Unification::Same => return Ok(()),
            // Both sides have a head once the holes known filled are read
            // through: one of them was the flexible one, the one whose node
            // comes first in the source, which is the same in every order;
            // the holes are kept in the order they were numbered in, which
            // is not.
            Unification::Rigid(left, right) => {
                let at = |(_, entry): &(Cell, Hole)| {
                    world
                        .made_at(entry.stands)
                        .1
                        .map_or((u32::MAX, u32::MAX), |place| (place.statement, place.node))
                };
                let mut flexible: Option<(Cell, Hole)> = None;
                for index in indices(0..checker.unify_filled(question).len()) {
                    let hole = checker.unify_filled(question)[index];
                    if let Some(found) = described(hole, world).await
                        && flexible.is_none_or(|least| at(&found) < at(&least))
                    {
                        flexible = Some(found);
                    }
                }
                return unify_rigid(question, (left, right), checker)
                    .await
                    .map_err(|refused| placed(flexible, refused, world));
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
                    post(checker.unify_once_filled(question, hole)).await;
                    return Ok(());
                }
                fill(acting, hole, checker.solved(Solution::Kind(kind))).await;
                question = checker.unify_once_filled(question, hole);
            }
            Unification::Solve { hole, spine, body } => {
                let flexible = described(hole, world).await;
                let Some((_, entry)) = flexible else {
                    return Err(conflict(question, None, world));
                };
                // A hole its node's form decides is waited on, and read
                // through once the form has written it.
                if world.decided_by_its_rule(entry.stands) {
                    post(checker.unify_once_filled(question, hole)).await;
                    return Ok(());
                }
                let type_ = match spine {
                    0 => None,
                    _ => Some(type_told((question, entry.type_), world).await?),
                };
                let other = match checker.growing().form(body) {
                    Form::Unknown { unknown, .. } => entry_of(unknown, world).await,
                    _ => None,
                };
                let solution = solution_of((entry, other), (spine, type_, body), world)
                    .ok_or_else(|| conflict(question, flexible, world))?;
                fill(acting, hole, checker.solved(solution)).await;
                // Told at levels of its own, the solution is read again to
                // fit as the pair asked.
                if checker.unify_comparison(question) != Comparison::Fits {
                    return Ok(());
                }
                question = checker.unify_once_filled(question, hole);
            }
            Unification::Prune { prune, flexible } => {
                match pruned((question, prune), acting, world).await? {
                    Some(pruned) => question = checker.unify_once_filled(question, pruned),
                    // No hole can be made over the variables kept until
                    // one of the two is told.
                    None => {
                        let pruned = world.pruning(prune).hole();
                        post(checker.unify_once_filled(question, pruned)).await;
                        if flexible != pruned {
                            post(checker.unify_once_filled(question, flexible)).await;
                        }
                        return Ok(());
                    }
                }
            }
            // In the trial of what a branch taught, each hole met is read
            // once told, and the pair again.
            Unification::Waits(holes) if taught => {
                for index in indices(0..holes.read(checker).len()) {
                    let waits_on = holes.read(checker)[index];
                    final_value::<Solved>(FactRef::Made(waits_on)).await;
                    question = checker.unify_once_filled(question, waits_on);
                }
            }
            Unification::Waits(holes) => {
                for index in indices(0..holes.read(checker).len()) {
                    let waits_on = holes.read(checker)[index];
                    post(checker.unify_once_filled(question, waits_on)).await;
                }
                return Ok(());
            }
            Unification::Conflict { hole } => {
                let flexible = described(hole, world).await;
                return Err(conflict(question, flexible, world));
            }
            // What a branch taught waits on the hole, and decides it last.
            Unification::Taught { hole } => {
                post(checker.unify_once_filled(question, hole)).await;
                // One trial for the pair, whichever holes were known
                // told when it was met.
                post(Taught(checker.unify_as_met(question))).await;
                return Ok(());
            }
            // A solution the store cannot write yet is a form not built,
            // counted apart, and no fault of the program.
            Unification::Unwritten { hole, form } => {
                let flexible = described(hole, world).await;
                let member = checker.unify_member(question);
                let refused = checker.member_fault(member, Wrong::Unwritten(form));
                return Err(placed(flexible, refused, world));
            }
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
/// pruned with it. Renamings only, as the elaboration-zoo prunes. The
/// pruned hole; none where no hole can be made over the variables kept.
#[waits]
fn pruned<'w, 'b>(
    (question, prune): (Unify, Prune),
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Option<Cell>, Refusal> {
    let checker = &world.world;
    let malformed = move || checker.member_fault(checker.unify_member(question), Wrong::Malformed);
    let hole = world.pruning(prune).hole();
    let Some(entry) = entry_of(hole, world).await else {
        return Err(malformed());
    };
    // A hole its node's form decides is not pruned: the pair waits on it.
    if world.decided_by_its_rule(entry.stands) {
        return Ok(None);
    }
    // The pruned hole's type, as told.
    let type_ = match entry.type_ {
        Some(type_) => match checker.solution(final_value::<Solved>(FactRef::Made(type_)).await) {
            Solution::Scoped(term, _) => Some(term),
            _ => return Err(malformed()),
        },
        None => None,
    };
    let Some((scope, kept_type)) = pruned_scope(prune, (entry.scope, type_), world).await? else {
        return Ok(None);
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
    Ok(Some(hole))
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
