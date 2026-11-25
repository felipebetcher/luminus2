//! Unification (`scratchpad/kernel-on-machine/design.md`, `Unify`): the
//! function that performs `Unify`, and the equation of two values of one
//! hole.
//!
//! - **`Unify`** is a loop. The pair is read at its weak heads, through
//!   the checker's reader, as it stands, which says what to do
//!   (`rename.rs`, `unification`), and the function does it:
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
//!   - no rule fits until one of some holes has a head: the rule reads the
//!     first its reading lacks by its head (`head`), waiting in place, and
//!     reads the pair again;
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
//! - **Why the rule tells the same in every order.** Each step is split
//!   in two (`rename.rs`):
//!   - what it tells comes from the pair as it stands, every hole taken as
//!     flexible: a hole at a head is solved, and a hole met is written as
//!     its mention or pruned, told or not. A hole solved that is told meets
//!     what it was told in its class, where the engine takes the two apart
//!     or hands them to the language's equation. No such step reads
//!     whether a hole is told: the walks that tell are handed no read of
//!     it;
//!   - only where nothing is told of the pair as it stands does the step go
//!     on, through the holes the pair waits on: the first its reading
//!     lacks is read by `head`, which waits in place until the hole's
//!     class holds a head, and the pair is read again with it read through
//!     (`HolesRead`). No reading answers while the first hole it found open
//!     stays open, so waiting on that one alone wakes the rule exactly
//!     where a wait on any of them would have answered
//!     (`../proof/Necessity.v`, `waiting_on_the_first_is_enough`). Going on
//!     takes the pair further apart and tells nothing in place of what the
//!     pair as it stands tells.
//!
//!   The trial of what a branch taught is posted in every order, and decides
//!   its hole only where nothing else did: it runs at a barrier, where the
//!   hole's settled value is read once and for all, and compares with a
//!   hole told there, so it is kept with no change or given up.
//! - **The language's equation** (`Solution` for `Solved`): the engine
//!   meets two values of one hole and takes apart two of one head; a pair
//!   it cannot take apart, two heads that differ or a value that is
//!   `Other` or `Waits`, is the same value at the hole's one scope
//!   (`luminus_checker::same_solutions`, which requires `Converts`).
//!
//! Time: each reading O(the nodes written, and the values read to write
//! them); one reading more for each prune, and for each hole read by its
//! head, which the reading then holds; each prune O(the variables kept,
//! each an inversion and a rename of its type).

use luminus_checker::{
    Comparison, SolutionNode, Solved, SolvedHead, Unify, Wrong, same_solutions, unify_rigid,
};
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Descriptions, Hole, Refusal, Shape,
    Solution, Stage, head, head_of_either, indices, post, settled_value, tell, told as told_now,
    waits,
};
use luminus_terms::{Binder, Form, Term};

use crate::Elaborating;
use crate::holes::{Described, HoleDescription, Stands, TypeOfHole, entry as entry_of, made_under};
use crate::rename::{HolesRead, Prune, Step, Unification, heads_as_met, pruned_scope, unification};

/// The values a hole is told, as the engine's holes read them: another
/// hole of its scope, a term written under its scope, or a kind
/// (`luminus_checker`, `holes.rs`). Each is read off the value alone.
impl<'b> Solution<Elaborating<'b>> for Solved {
    /// A node of the store that grows with a hole for each part, at the
    /// scope of the hole, or a kind.
    type Head = SolvedHead;
    /// A part of an imitation is a hole any rule may tell.
    type Described = Described;

    fn hole(hole: Hole, world: &Elaborating<'b>) -> Solved {
        world.world.solved(SolutionNode::Hole(hole))
    }

    fn shape(self, world: &Elaborating<'b>, parts: &mut Vec<Solved>) -> Shape<SolvedHead> {
        world.world.solution_shape(self, parts)
    }

    fn with_parts(head: SolvedHead, parts: &[Solved], world: &Elaborating<'b>) -> Solved {
        world.world.with_parts(head, parts)
    }

    fn depth(self, world: &Elaborating<'b>) -> u32 {
        world.world.solution_depth(self)
    }

    /// The part `index` of the imitation of `of` at `head`, the parts
    /// before it `before`: a hole any rule may tell, at `of`'s scope under
    /// the binders of the head above the part, each at the type an
    /// earlier part is (`World::part_scope`), standing where `of` stands,
    /// under what a branch taught there.
    fn part(
        of: Hole,
        head: SolvedHead,
        index: u32,
        before: &[Hole],
        world: &Elaborating<'b>,
        descriptions: Descriptions<'_>,
    ) -> Described {
        let around = world
            .described_in(of, descriptions)
            .expect("a hole read by its head was made with what its maker said");
        let scope = world.world.part_scope(around.scope, head, index, before);
        Described(world.described.intern(HoleDescription {
            stands: Stands::Part { of, head, index },
            at: around.at,
            scope,
            type_: None,
            gives: None,
            under: world.world.scope_taught(scope),
        }))
    }
}

/// That two values of one hole are one, where the engine cannot take the
/// pair apart: two heads that differ, or a value that is `Other` or
/// `Waits` (`luminus_checker::same_solutions`, which requires
/// `Converts`).
#[waits]
pub(crate) fn equate<'w, 'b>(
    first: Solved,
    second: Solved,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    same_solutions((first, second), &world.world).await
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Taught(pub(crate) Unify);

impl Action for Taught {}

impl<'b> Choice<Elaborating<'b>> for Taught {
    const STAGE: Stage = crate::forms::entries::DEFAULT;
}

#[waits]
pub(crate) fn taught<'w, 'b>(
    action: Taught,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    unified((action.0, true), acting, world).await
}

/// The rule for `Unify`, `taught` where a pair read under a refinement the
/// flexible hole's scope lacks may solve it: a loop that reads the pair on
/// the store as it is, takes one step, and reads again.
#[waits]
fn unified<'w, 'b>(
    (question, taught): (Unify, bool),
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    // What the run has read of the holes, what it filled, and what it
    // waits on in place of solving or pruning.
    let mut told: Array<Hole> = Array::new();
    let mut filled: Array<(Hole, Solved)> = Array::new();
    let mut waited: Array<Hole> = Array::new();
    loop {
        let reading = HolesRead {
            told: told.read(checker),
            filled: filled.read(checker),
            waited: waited.read(checker),
            waiting: false,
        };
        let Step { said, standing } = unification(question, (taught, reading), world).await?;
        // Gone on through told holes, the pair as it stands still waits on
        // those of `standing` not told: what it tells once they are is
        // what it would have told in an order that told them first.
        let standing = Array::of(
            standing
                .read(checker)
                .iter()
                .copied()
                .filter(|hole| !told.read(checker).contains(hole)),
            checker,
        );
        // The trial of what a branch taught decides its hole only where
        // nothing else did: it runs at a barrier, where the hole's settled
        // value is read once and for all, and a hole with a value there is
        // read through and compared, so the trial is kept with no change
        // or given up. A class of values that all wait settles at its least
        // value by structure, so the hole is read through there and not
        // solved.
        if let Unification::Solve { hole, .. } = said
            && taught
            && !told.read(checker).contains(&hole)
            && settled_value::<Solved>(acting, hole).await.is_some()
        {
            told = told.with(hole, checker);
            continue;
        }
        match said {
            Unification::Same if standing.read(checker).is_empty() => return Ok(()),
            Unification::Same => told = read_told((standing, told), world).await,
            Unification::Rigid(left, right) => {
                if let Err(refused) = unify_rigid(question, (left, right), checker).await {
                    return Err(placed(met_at(question, world).await, refused, world));
                }
                if standing.read(checker).is_empty() {
                    return Ok(());
                }
                told = read_told((standing, told), world).await;
            }
            // The kind is one part of the pair: the rest is compared once
            // it is read through, as the run told it.
            Unification::Kind { hole, kind } => {
                let solved = checker.solved(SolutionNode::Kind(kind));
                tell(acting, hole, solved).await;
                filled = filled.with((hole, solved), checker);
            }
            Unification::Solve { hole, spine, body } => {
                // The prototype of one order, level 3: before a hole is
                // solved, the pair is read through every hole of it that
                // holds a value, the solved one and those of its solution,
                // so the occurs check meets what they were told.
                if std::env::var("LUMINUS_ONE_ORDER")
                    .is_ok_and(|level| level == "3" || level == "4" || level == "5")
                    && std::env::var_os("LUMINUS_NO_READ_THROUGH").is_none()
                {
                    let mentioned = Array::of(
                        std::iter::once(hole)
                            .chain(checker.growing().unknowns(body))
                            .filter(|cell| cell.named().is_none()),
                        checker,
                    );
                    let mut grew = false;
                    for index in indices(0..mentioned.read(checker).len()) {
                        let cell = mentioned.read(checker)[index];
                        if told.read(checker).contains(&cell) {
                            continue;
                        }
                        let now: Option<Solved> = told_now(cell).await;
                        if now.is_some() {
                            told = told.with(cell, checker);
                            grew = true;
                        }
                    }
                    if grew {
                        continue;
                    }
                }
                let (_, entry) = described(hole, world).await;
                let type_ = match (spine, entry.type_) {
                    (0, _) => None,
                    (_, Some(type_)) => Some(type_read((question, type_), world).await?),
                    (_, None) => return Err(malformed(question, world)),
                };
                let other = match checker.growing().form(body) {
                    Form::Unknown { unknown, .. } => Some(entry_of(unknown, world).await),
                    _ => None,
                };
                let Some(solution) = solution_of((entry, other), (spine, type_, body), world)
                else {
                    return Err(conflict(question, met_at(question, world).await, world));
                };
                let solved = checker.solved(solution);
                tell(acting, hole, solved).await;
                // Told at levels of its own, the solution is read again to
                // fit as the pair asked, read as the run told it. A hole
                // told another hole of its scope is that hole, and the pair
                // is one: no level of its own was written.
                if checker.unify_comparison(question) != Comparison::Fits
                    || matches!(solution, SolutionNode::Hole(_))
                {
                    if standing.read(checker).is_empty() {
                        return Ok(());
                    }
                    told = read_told((standing, told), world).await;
                    continue;
                }
                filled = filled.with((hole, solved), checker);
            }
            Unification::Prune { prune, flexible } => {
                let pruned_hole = world.pruning(prune).hole();
                match pruned((question, prune), (acting, reading), world).await? {
                    Some(solved) => filled = filled.with((pruned_hole, solved), checker),
                    // No hole can be made over the variables kept: the pair
                    // waits on the hole and on `flexible`, and goes on
                    // through them once told; where both are told, at once,
                    // the hole being waited on now.
                    None => {
                        waited = waited.with(pruned_hole, checker);
                        let holes = Array::of(
                            [
                                Some(pruned_hole),
                                (flexible != pruned_hole).then_some(flexible),
                            ]
                            .into_iter()
                            .flatten()
                            .filter(|hole| !told.read(checker).contains(hole)),
                            checker,
                        );
                        if !holes.read(checker).is_empty() {
                            told = read_told((holes, told), world).await;
                        }
                    }
                }
            }
            // In the trial of what a branch taught, each hole met is read
            // once it has a head, and the pair again.
            Unification::Waits(holes) if taught => {
                for index in indices(0..holes.read(checker).len()) {
                    let hole = holes.read(checker)[index];
                    let _: Solved = head(hole).await;
                    told = told.with(hole, checker);
                }
            }
            Unification::Waits(holes) => {
                told = read_told((holes, told), world).await;
            }
            Unification::Conflict => {
                return Err(conflict(question, met_at(question, world).await, world));
            }
            // What a branch taught waits on the hole, and decides it last.
            Unification::Taught { hole } => {
                post(Taught(question)).await;
                told = read_told((Array::of([hole], checker), told), world).await;
            }
            // A solution the store cannot write yet tells nothing: the pair
            // waits on the holes at its heads, and goes on through them once
            // told. Where every one is told, it is a form not built, counted
            // apart, and no fault of the program.
            Unification::Unwritten(form) => {
                let mut heads = Array::new();
                for head in heads_as_met(question, world) {
                    let Some(head) = head else { continue };
                    if !told.read(checker).contains(&head) && head.decided().is_some() {
                        heads = heads.with(head, checker);
                    }
                }
                if !heads.read(checker).is_empty() {
                    told = read_told((heads, told), world).await;
                    continue;
                }
                let member = checker.unify_member(question);
                let refused = checker.member_fault(member, Wrong::Unwritten(form));
                return Err(placed(met_at(question, world).await, refused, world));
            }
        }
    }
}

/// `told`, with the first of `holes` it does not hold, once that hole's
/// class has a head (`head`): the rule waits there, in place, and the
/// pair is read again. No reading answers while the first hole it found
/// open stays open, so waiting on that one alone wakes the rule exactly
/// where a wait on any of them would have answered. A pair waits only on
/// holes its reading has not told, so each wait grows the reading by one.
#[waits]
fn read_told<'w, 'b>(
    (holes, told): (Array<Hole>, Array<Hole>),
    world: &'w Elaborating<'b>,
) -> Array<Hole> {
    let checker = &world.world;
    let mut open = holes
        .read(checker)
        .iter()
        .copied()
        .filter(|hole| !told.read(checker).contains(hole));
    let Some(first) = open.next() else {
        unreachable!("a pair no rule fits waits on a hole its reading has not told");
    };
    // The prototype of one order waits on either of the first two holes.
    let either = std::env::var_os("LUMINUS_ONE_ORDER").is_some_and(|level| level != "0")
        && std::env::var_os("LUMINUS_NO_EITHER").is_none();
    let second = open.next();
    // A hole that stands for a node is decided by its node's form alone:
    // the pair waits on it, and on either of two only where it is none.
    let node = matches!(
        entry_of(first, world).await.stands,
        crate::holes::Stands::Node { .. }
    );
    let either = either && !(node && std::env::var_os("LUMINUS_NODE_WAITS").is_some());
    let read = match second.filter(|_| either) {
        None => {
            let _: Solved = head(first).await;
            first
        }
        Some(second) => {
            let (read, _): (Hole, Solved) = head_of_either(first, second).await;
            read
        }
    };
    let mut told = told.with(read, checker);
    // Woken, the reading takes every hole it waited for that holds a
    // value by now, so the pair is read again once.
    if either && std::env::var_os("LUMINUS_ONE_AT_A_TIME").is_none() {
        for index in indices(0..holes.read(checker).len()) {
            let hole = holes.read(checker)[index];
            if told.read(checker).contains(&hole) {
                continue;
            }
            let now: Option<Solved> = told_now(hole).await;
            if now.is_some() {
                told = told.with(hole, checker);
            }
        }
    }
    told
}

/// Where a conflict of the pair `question` stands, read once one is met:
/// of the holes at the heads of its two sides as its comparison met them,
/// the one whose node comes first in the source. That pair is the
/// action's value, the same in every order; what was told before the
/// conflict was met is not.
#[waits]
fn met_at<'w, 'b>(question: Unify, world: &'w Elaborating<'b>) -> Option<(Hole, HoleDescription)> {
    let at = |(_, entry): &(Hole, HoleDescription)| {
        world
            .made_at(entry.stands)
            .1
            .map_or((u32::MAX, u32::MAX), |place| (place.statement, place.node))
    };
    let mut flexible: Option<(Hole, HoleDescription)> = None;
    for head in heads_as_met(question, world) {
        let Some(hole) = head else { continue };
        let found = described(hole, world).await;
        if flexible.is_none_or(|least| at(&found) < at(&least)) {
            flexible = Some(found);
        }
    }
    flexible
}

/// `hole`, with what its maker said it is.
#[waits]
fn described<'w, 'b>(hole: Hole, world: &'w Elaborating<'b>) -> (Hole, HoleDescription) {
    (hole, entry_of(hole, world).await)
}

/// The refusal of a pair that cannot be one: a conflict placed at its
/// flexible hole's node (`placed`).
fn conflict(
    question: Unify,
    flexible: Option<(Hole, HoleDescription)>,
    world: &Elaborating<'_>,
) -> Refusal {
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
fn placed(
    flexible: Option<(Hole, HoleDescription)>,
    refused: Refusal,
    world: &Elaborating<'_>,
) -> Refusal {
    match flexible.and_then(|(_, entry)| world.made_at(entry.stands).1) {
        Some(place) => world.world.placed_at_node(refused, place),
        None => refused,
    }
}

/// The type of a hole, at its head (`head`): a term at the hole's scope
/// whose parts are mentions of the type's part holes. A part met where a
/// solution or a prune renames it is a hole met, as any.
#[waits]
fn type_read<'w, 'b>(
    (question, type_): (Unify, Hole),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let read: Solved = if std::env::var("LUMINUS_IMITATION").is_ok_and(|at| at.contains("type")) {
        luminus_rules::imitation(type_).await
    } else {
        head(type_).await
    };
    checker
        .solution_term(read)
        .ok_or_else(|| malformed(question, world))
}

/// The refusal of a `Unify` whose holes are not as their makers said.
fn malformed(question: Unify, world: &Elaborating<'_>) -> Refusal {
    let checker = &world.world;
    checker.member_fault(checker.unify_member(question), Wrong::Malformed)
}

/// What a hole, `entry` what it is, is told: another hole of its scope
/// where the solution is that hole, `other` what it is, mentioned in
/// place and decided by unification, else the term at its scope; under a function over the `spine`
/// binders of its type, `type_`, where it has a spine.
fn solution_of(
    (entry, other): (HoleDescription, Option<HoleDescription>),
    (spine, type_, body): (u32, Option<Term>, Term),
    world: &Elaborating<'_>,
) -> Option<SolutionNode> {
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
                if other.scope == entry.scope && identity && unknown.decided().is_none() {
                    return Some(SolutionNode::Hole(unknown));
                }
            }
            body
        }
        Some(type_) => function_over(type_, spine, body, world)?,
    };
    Some(SolutionNode::Scoped(term, entry.scope))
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
/// pruned with it, whether it was told or not: what it was told meets that
/// as an equation. Renamings only, as the elaboration-zoo prunes. What it
/// was told; none where no hole can be made over the variables kept.
#[waits]
fn pruned<'w, 'b>(
    (question, prune): (Unify, Prune),
    (acting, reading): (Acting, HolesRead<'w>),
    world: &'w Elaborating<'b>,
) -> Result<Option<Solved>, Refusal> {
    let checker = &world.world;
    let hole = world.pruning(prune).hole();
    // A hole its rule decides is not pruned: the pair waits on it.
    if hole.decided().is_some() {
        return Ok(None);
    }
    let entry = entry_of(hole, world).await;
    // The pruned hole's type, at its head.
    let type_ = match entry.type_ {
        Some(type_) => Some(type_read((question, type_), world).await?),
        None => None,
    };
    let Some((scope, kept_type)) =
        pruned_scope((prune, reading), (entry.scope, type_), world).await?
    else {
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
    if let (Some(type_hole), Some(kept_type)) = (entry_of(new, world).await.type_, kept_type) {
        tell(
            acting,
            type_hole,
            checker.solved(SolutionNode::Scoped(kept_type, scope)),
        )
        .await;
    }
    let Some(told) = told_pruned(prune, new, type_, world) else {
        return Err(malformed(question, world));
    };
    let solved = checker.solved(SolutionNode::Scoped(told, entry.scope));
    tell(acting, hole, solved).await;
    Ok(Some(solved))
}

/// What the pruned hole is told: the new hole mentioned by the variables
/// kept, under a function over its spine where the spine is pruned, of
/// the binders and the kind of its type.
fn told_pruned(
    prune: Prune,
    new: Hole,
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
