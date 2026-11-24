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
//! - **Why the rule tells the same in every order.** The rule is the one
//!   that reads a hole's absence in propagation
//!   (`scratchpad/kernel-on-machine/design.md`, Instants), so it declares
//!   it (`ReadsAbsence`), and the engine hands it, and no other rule, what
//!   makes the read (`Absence`). Each step is split in two (`rename.rs`):
//!   - what it tells comes from the pair as it stands, every hole taken as
//!     flexible: a hole at a head is solved, and a hole met is written as
//!     its mention or pruned, told or not. A hole solved that is told meets
//!     what it was told as an equation (`Equate`), whose values it is
//!     settled at the least of. No such step can read whether a hole is
//!     told: the walks that tell are handed no read of it;
//!   - only where nothing is told of the pair as it stands does the step go
//!     on, through the holes the pair waits on that its reading has told
//!     (`HolesRead`): the told ones among those it read all at one instant
//!     (`as_they_are`), and what its own run filled, read as the run told
//!     it. Going on takes the pair further apart and tells nothing in place
//!     of what the pair as it stands tells.
//!
//!   The trial of what a branch taught is posted in every order, and decides
//!   its hole only where nothing else did: it runs at a barrier, where a
//!   hole's absence is read once and for all, and compares with a hole told
//!   there, so it is kept with no change or given up.
//! - **`Equate`**, the language's `Equation`, an action the engine posts
//!   where two values meet at a hole: two values of one hole, at its one
//!   scope, are the same value (`luminus_checker::same_solutions`, which
//!   requires `Converts`).
//!
//! Time: each reading O(the nodes written, and the values read to write
//! them); one reading more for each prune, and for each wait on a set of
//! holes, which a filling of any of them ends; each prune O(the variables kept, each an inversion and
//! a rename of its type).

use luminus_checker::{
    Comparison, Lead, Solution, Solved, Unify, Wrong, same_solutions, unify_rigid,
};
use luminus_rules::{
    Absence, Acting, Action, Array, Cell, Equation, ReadsAbsence, Refusal, Shape,
    Value as RuleValue, ValueId, any_filled, as_they_are, attempt, fill, indices, lead, post,
    region, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Binder, Form, Term};
use std::cmp::Ordering;

use crate::Elaborating;
use crate::holes::{Hole, Stands, TypeOfHole, entry as entry_of, made_under};
use crate::rename::{HolesRead, Prune, Step, Unification, heads_as_met, pruned_scope, unification};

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
    /// A hole its rule alone decides (`Stands::decided_by_its_rule`).
    fn decided(description: ValueId, world: &Elaborating<'b>) -> bool {
        let hole: Hole = *world.described.get(Handle::of(description));
        hole.stands.decided_by_its_rule()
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
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        crate::order::solutions(
            Solved::of(first),
            Solved::of(second),
            crate::order::Ordered { world, described },
        )
    }
}

#[waits]
pub(crate) fn equate<'w, 'b>(
    action: Equate,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let (first, second) = *world.equations.get(action.0);
    same_solutions((first, second), &world.world).await?;
    if luminus_structures::prototype::in_run() {
        luminus_checker::prototype::record_shape(first, &world.world).await?;
        luminus_checker::prototype::record_shape(second, &world.world).await?;
        luminus_structures::prototype::equated(
            <u64 as RuleValue>::of(first.id()),
            <u64 as RuleValue>::of(second.id()),
        );
    }
    Ok(())
}

/// A read of `hole` by its head, for the prototype's census: `lead` the
/// value it read, `kind` who read it.
#[waits]
pub(crate) fn read_by_head<'w, 'b>(
    lead: ValueId,
    kind: &'static str,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    if luminus_structures::prototype::in_run() {
        luminus_checker::prototype::record_shape(Solved::of(lead), &world.world).await?;
        luminus_structures::prototype::read(<u64 as RuleValue>::of(lead), kind);
    }
    Ok(())
}

/// How `Unify` goes on through the holes a pair waits on (the
/// prototype's forms).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Waiting {
    /// It reads which are told now, all at one instant, and waits on any
    /// (`as_they_are`, `any_filled`): the base.
    AsTheyAre,
    /// A `Through` for each hole, which carries the holes the run read
    /// through, filled and waited on.
    ThroughWithSets,
    /// A `Through` for each hole, which carries the pair and the hole
    /// alone: one for each pair and hole met (form A).
    Through,
    /// As `AsTheyAre`, but a step whose outcome a later tell could undo
    /// waits, and is taken at a barrier (`Undecided`; form B).
    Barrier,
    /// A read through holes answers a stable head or the holes it is
    /// blocked on; only a stable answer decides, and a pair blocked waits
    /// on any of its holes, in place, with no barrier (form A').
    Blocked,
}

/// The form `Unify` goes on by.
pub(crate) const WAITING: Waiting = Waiting::Blocked;

/// The rule for `Unify`: it reads which holes are told now only where it
/// does not go on by `Through`.
#[waits]
pub(crate) fn unify<'w, 'b>(
    action: Unify,
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let empty = (Array::new(), Array::new(), Array::new());
    let reads_now = matches!(
        WAITING,
        Waiting::AsTheyAre | Waiting::Barrier | Waiting::Blocked
    );
    let reads = (absence.acting(), reads_now.then_some(absence));
    unified((action, false, false), reads, empty, world).await
}

/// A pair whose step would take an outcome a later tell could undo, one
/// that reads a hole not told as no variable (`left_out`): the step is
/// taken at a barrier, the least first, where nothing more is told before
/// it, reading the holes as they are then (form B).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Undecided(pub(crate) Unify);

impl RuleValue for Undecided {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Undecided {
        Undecided(Unify::of(id))
    }
}

/// The stage of `Undecided`: the first after propagation.
pub(crate) const UNDECIDED: luminus_rules::Stage = luminus_rules::Stage(1);

impl Action for Undecided {
    fn stage(self) -> luminus_rules::Stage {
        UNDECIDED
    }
}

impl ReadsAbsence for Undecided {}

/// The rule for `Undecided`: the pair read again, its outcomes taken as
/// the holes stand at the barrier.
#[waits]
pub(crate) fn undecided<'w, 'b>(
    action: Undecided,
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    luminus_structures::prototype::count("2 runs of Undecided, at a barrier", 1);
    let empty = (Array::new(), Array::new(), Array::new());
    let reads = (absence.acting(), Some(absence));
    unified((action.0, false, true), reads, empty, world).await
}

/// A pair to unify gone on through one hole it waits on, once that hole
/// is told (`scratchpad/kernel-on-machine/engine-interface.md`, section 3,
/// the prototype): the pair, what the run that posted it had read through
/// (`told`), filled and waited on, and the hole. One is posted for each
/// hole a reading waits on, in place of a read of which of them are told
/// now (`as_they_are`) and a wait on any (`any_filled`), as LVish posts a
/// handler for each: the set posted is the same in every order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Through(pub(crate) Handle<Going>);

/// What a `Through` goes on with: the pair, the holes read through, the
/// holes filled with what the run told them and the holes waited on, each
/// by its index so that two runs that read one set name one `Through`;
/// and the hole it goes through.
pub(crate) type Going = (Unify, Box<[Cell]>, Box<[(Cell, Solved)]>, Box<[Cell]>, Cell);

impl RuleValue for Through {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Through {
        Through(Handle::of(id))
    }
}

impl Action for Through {}

/// The rule for `Through`: once its hole is told, the pair read again with
/// it read through.
#[waits]
pub(crate) fn through<'w, 'b>(
    action: Through,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let going: &'w Going = world.throughs.get(action.0);
    let (question, hole) = (going.0, going.4);
    if let Some(waits_on) = hole.hole() {
        lead::<Lead>(waits_on).await;
    }
    luminus_structures::prototype::count("2 runs of Through", 1);
    let told = Array::of(going.1.iter().copied().chain([hole]), checker);
    let filled = Array::of(going.2.iter().copied(), checker);
    let waited = Array::of(going.3.iter().copied(), checker);
    unified(
        (question, false, false),
        (acting, None),
        (told, filled, waited),
        world,
    )
    .await
}

/// A `Through` posted for each hole of `holes` the run has not read through:
/// what the run goes on with once any is told.
#[waits]
fn through_each<'w, 'b>(
    question: Unify,
    (holes, told, filled, waited): (Array<Cell>, Array<Cell>, Array<(Cell, Solved)>, Array<Cell>),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    luminus_structures::prototype::count(
        "2 readings that wait, each posting a Through for each hole",
        1,
    );
    for index in indices(0..holes.read(checker).len()) {
        let hole = holes.read(checker)[index];
        if hole.hole().is_none() || told.read(checker).contains(&hole) {
            continue;
        }
        let through = going_through(question, (told, filled, waited), hole, world);
        luminus_structures::prototype::count("2 Throughs posted, with those posted before", 1);
        post(through).await;
    }
    Ok(())
}

/// The `Through` of `question` past `hole`, its sets by index.
fn going_through(
    question: Unify,
    (told, filled, waited): (Array<Cell>, Array<(Cell, Solved)>, Array<Cell>),
    hole: Cell,
    world: &Elaborating<'_>,
) -> Through {
    let checker = &world.world;
    // Form A carries the pair and the hole alone.
    let alone = WAITING == Waiting::Through;
    let (told, filled, waited) = match alone {
        true => (Array::new(), Array::new(), Array::new()),
        false => (told, filled, waited),
    };
    let mut told: Vec<Cell> = told.read(checker).to_vec();
    told.sort_by_key(|cell| cell.index());
    told.dedup();
    let mut filled: Vec<(Cell, Solved)> = filled.read(checker).to_vec();
    filled.sort_by_key(|(cell, _)| cell.index());
    let mut waited: Vec<Cell> = waited.read(checker).to_vec();
    waited.sort_by_key(|cell| cell.index());
    waited.dedup();
    Through(
        world
            .throughs
            .intern((question, told.into(), filled.into(), waited.into(), hole)),
    )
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
    let empty = (Array::new(), Array::new(), Array::new());
    let reading = unified(
        (action.0, true, true),
        (absence.acting(), Some(absence)),
        empty,
        world,
    );
    let _ = attempt(absence.acting(), reading).await;
    Ok(())
}

/// The rule for `Unify`, `taught` where a pair read under a refinement the
/// flexible hole's scope lacks may solve it: a loop that reads the pair on
/// the store as it is, takes one step, and reads again.
#[waits]
fn unified<'w, 'b>(
    (question, taught, deciding): (Unify, bool, bool),
    (acting, absence): (Acting, Option<Absence>),
    (told, filled, waited): (Array<Cell>, Array<(Cell, Solved)>, Array<Cell>),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    // What the run has read of the holes, what it filled, and what it
    // waits on in place of solving or pruning.
    let (mut told, mut filled, mut waited) = (told, filled, waited);
    // The holes read at a barrier as not told (`Undecided`).
    let mut absent: Array<Cell> = Array::new();
    loop {
        let reading = HolesRead {
            told: told.read(checker),
            filled: filled.read(checker),
            waited: waited.read(checker),
            waiting: false,
            absent: absent.read(checker),
        };
        let Step {
            said,
            standing,
            undecided,
        } = unification(question, (taught, reading), world).await?;
        // A step that would read a hole not told as no variable waits on
        // it, and is taken at a barrier where nothing told it. At the
        // barrier, the holes are read as they are, and those not told read
        // as no variable.
        if !undecided.is_empty() {
            match (deciding, absence) {
                (true, Some(absence)) => {
                    told = read_now((undecided, told), absence, world).await;
                    for index in indices(0..undecided.read(checker).len()) {
                        let hole = undecided.read(checker)[index];
                        if !told.read(checker).contains(&hole) {
                            absent = absent.with(hole, checker);
                        }
                    }
                    continue;
                }
                _ => {
                    luminus_structures::prototype::count(
                        "2 steps blocked where today reads a place as no variable",
                        1,
                    );
                    if WAITING == Waiting::Barrier {
                        post(Undecided(question)).await;
                    }
                }
            }
        }
        // Gone on through told holes, the pair as it stands still waits on
        // those of `standing` not told: what it tells once they are is
        // what it would have told in an order that told them first.
        let standing = Array::of(
            standing
                .read(checker)
                .iter()
                .copied()
                .filter(|cell| cell.hole().is_some() && !told.read(checker).contains(cell)),
            checker,
        );
        // The trial of what a branch taught decides its hole only where
        // nothing else did: it runs at a barrier, where the hole's absence
        // is read once and for all, and a hole told there is read through
        // and compared, so the trial is kept with no change or given up.
        if let (Unification::Solve { hole, .. }, true, Some(absence)) = (said, taught, absence)
            && !told.read(checker).contains(&hole)
        {
            let before = told.read(checker).len();
            told = read_now((Array::of([hole], checker), told), absence, world).await;
            if told.read(checker).len() > before {
                continue;
            }
        }
        match said {
            Unification::Same if standing.read(checker).is_empty() => return Ok(()),
            Unification::Same => match absence {
                Some(absence) => told = read_told((standing, told), absence, world).await,
                None => {
                    return through_each(question, (standing, told, filled, waited), world).await;
                }
            },
            Unification::Rigid(left, right) => {
                if let Err(refused) = unify_rigid(question, (left, right), checker).await {
                    return Err(placed(met_at(question, world).await, refused, world));
                }
                if standing.read(checker).is_empty() {
                    return Ok(());
                }
                match absence {
                    Some(absence) => told = read_told((standing, told), absence, world).await,
                    None => {
                        return through_each(question, (standing, told, filled, waited), world)
                            .await;
                    }
                }
            }
            // The kind is one part of the pair: the rest is compared once
            // it is read through, as the run told it.
            Unification::Kind { hole, kind } => {
                let solved = checker.solved(Solution::Kind(kind));
                fill(acting, hole, solved).await;
                filled = filled.with((hole, solved), checker);
            }
            Unification::Solve { hole, spine, body } => {
                let (_, entry) = described(hole, world).await;
                let type_ = match spine {
                    0 => None,
                    _ => Some(type_told((question, entry.type_), world).await?),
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
                fill(acting, hole, solved).await;
                // Told at levels of its own, the solution is read again to
                // fit as the pair asked, read as the run told it. A hole
                // told another hole of its scope is that hole, and the pair
                // is one: no level of its own was written.
                if checker.unify_comparison(question) != Comparison::Fits
                    || matches!(solution, Solution::Hole(_))
                {
                    if standing.read(checker).is_empty() {
                        return Ok(());
                    }
                    match absence {
                        Some(absence) => told = read_told((standing, told), absence, world).await,
                        None => {
                            return through_each(question, (standing, told, filled, waited), world)
                                .await;
                        }
                    }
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
                            .filter(|cell| !told.read(checker).contains(cell)),
                            checker,
                        );
                        if !holes.read(checker).is_empty() {
                            match absence {
                                Some(absence) => {
                                    told = read_told((holes, told), absence, world).await;
                                }
                                None => {
                                    return through_each(
                                        question,
                                        (holes, told, filled, waited),
                                        world,
                                    )
                                    .await;
                                }
                            }
                        }
                    }
                }
            }
            // In the trial of what a branch taught, each hole met is read
            // once told, and the pair again.
            Unification::Waits(holes) if taught => {
                for index in indices(0..holes.read(checker).len()) {
                    let waits_on = holes.read(checker)[index];
                    if let Some(hole) = waits_on.hole() {
                        let read = lead::<Lead>(hole).await;
                        read_by_head(
                            read.id(),
                            "the unifier, in a trial of what a branch taught",
                            world,
                        )
                        .await?;
                    }
                    told = told.with(waits_on, checker);
                }
            }
            Unification::Waits(holes) => match absence {
                Some(absence) => told = read_told((holes, told), absence, world).await,
                None => {
                    return through_each(question, (holes, told, filled, waited), world).await;
                }
            },
            Unification::Decides(..) => unreachable!("a step hands no `Decides` on"),
            Unification::Conflict => {
                return Err(conflict(question, met_at(question, world).await, world));
            }
            // What a branch taught waits on the hole, and decides it last.
            Unification::Taught { hole } => {
                post(Taught(question)).await;
                let holes = Array::of([hole], checker);
                match absence {
                    Some(absence) => told = read_told((holes, told), absence, world).await,
                    None => {
                        return through_each(question, (holes, told, filled, waited), world).await;
                    }
                }
            }
            // A solution the store cannot write yet tells nothing: the pair
            // waits on the holes at its heads, and goes on through them once
            // told. Where every one is told, it is a form not built, counted
            // apart, and no fault of the program.
            Unification::Unwritten(form) => {
                let mut heads = Array::new();
                for head in heads_as_met(question, world) {
                    let Some(head) = head else { continue };
                    if head.hole().is_some()
                        && !told.read(checker).contains(&head)
                        && decided_by_its_rule(head, world).await
                    {
                        heads = heads.with(head, checker);
                    }
                }
                if !heads.read(checker).is_empty() {
                    match absence {
                        Some(absence) => told = read_told((heads, told), absence, world).await,
                        None => {
                            return through_each(question, (heads, told, filled, waited), world)
                                .await;
                        }
                    }
                    continue;
                }
                let member = checker.unify_member(question);
                let refused = checker.member_fault(member, Wrong::Unwritten(form));
                return Err(placed(met_at(question, world).await, refused, world));
            }
        }
    }
}

/// `told`, with those of `holes` that lead to a value, read as they are
/// all at one instant (`as_they_are`); where none of them does, read so
/// again once any of them is filled (Agda's `UnblockOnAny`): one wait for
/// the set, and one reading again for each hole of it filled. A pair waits
/// only on holes the reading has not told, so the reading grows.
#[waits]
fn read_told<'w, 'b>(
    (holes, told): (Array<Cell>, Array<Cell>),
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Array<Cell> {
    let checker = &world.world;
    let region = region().await;
    let cells = region.freeze(
        &holes
            .read(checker)
            .iter()
            .copied()
            .filter(|cell| cell.hole().is_some() && !told.read(checker).contains(cell))
            .collect::<Vec<Cell>>(),
    );
    let holes = region.freeze(
        &cells
            .iter()
            .filter_map(|cell| cell.hole())
            .collect::<Vec<luminus_rules::Hole>>(),
    );
    let [first, others @ ..] = holes else {
        unreachable!("a pair no rule fits waits on a hole its reading has not told");
    };
    let before = told.read(checker).len();
    let told = read_now((holes_array(cells, world), told), absence, world).await;
    if told.read(checker).len() > before {
        return told;
    }
    any_filled(*first, others).await;
    read_now((holes_array(cells, world), told), absence, world).await
}

/// `cells` as an array kept in the world.
fn holes_array(cells: &[Cell], world: &Elaborating<'_>) -> Array<Cell> {
    Array::of(cells.iter().copied(), &world.world)
}

/// `told`, with those of `holes` that lead to a value now, read as they
/// are all at one instant (`as_they_are`), 64 at a time: a hole read told
/// stays told, so a reading of more than 64 sees a store that holds at
/// least what its first 64 saw.
#[waits]
fn read_now<'w, 'b>(
    (holes, told): (Array<Cell>, Array<Cell>),
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Array<Cell> {
    let checker = &world.world;
    let region = region().await;
    let cells = region.freeze(
        &holes
            .read(checker)
            .iter()
            .copied()
            .filter(|cell| cell.hole().is_some() && !told.read(checker).contains(cell))
            .collect::<Vec<Cell>>(),
    );
    let holes = region.freeze(
        &cells
            .iter()
            .filter_map(|cell| cell.hole())
            .collect::<Vec<luminus_rules::Hole>>(),
    );
    let mut told = told;
    for chunk in indices(0..holes.len().div_ceil(64)) {
        let from = chunk * 64;
        let read = &holes[from..holes.len().min(from + 64)];
        let leading = as_they_are(absence, read).await;
        for (index, &cell) in cells[from..from + read.len()].iter().enumerate() {
            if leading.told(index) {
                told = told.with(cell, checker);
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
        let found = described(hole, world).await;
        if flexible.is_none_or(|least| at(&found) < at(&least)) {
            flexible = Some(found);
        }
    }
    flexible
}

/// `hole`, with what its maker said it is.
#[waits]
fn described<'w, 'b>(hole: Cell, world: &'w Elaborating<'b>) -> (Cell, Hole) {
    (hole, entry_of(hole, world).await)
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

/// The type a hole is told first, a term at its scope: the unifier's copy
/// (`Lead::told_first`).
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
    let Some(type_) = type_.hole() else {
        return Err(malformed());
    };
    let read = lead::<Lead>(type_).await;
    read_by_head(read.id(), "the unifier's copy of a type", world).await?;
    match read.told_first(checker) {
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
                if other.scope == entry.scope && identity && !other.stands.decided_by_its_rule() {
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
    let malformed = move || checker.member_fault(checker.unify_member(question), Wrong::Malformed);
    let hole = world.pruning(prune).hole();
    let entry = entry_of(hole, world).await;
    // A hole its node's form decides is not pruned: the pair waits on it.
    if entry.stands.decided_by_its_rule() {
        return Ok(None);
    }
    // The pruned hole's type, as told first: the unifier's copy.
    let type_ = match entry.type_ {
        Some(type_) => match type_.hole() {
            Some(type_) => match {
                let read = lead::<Lead>(type_).await;
                read_by_head(read.id(), "the unifier's copy of a type", world).await?;
                read
            }
            .told_first(checker)
            {
                Solution::Scoped(term, _) => Some(term),
                _ => return Err(malformed()),
            },
            None => return Err(malformed()),
        },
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
    let solved = checker.solved(Solution::Scoped(told, entry.scope));
    fill(acting, hole, solved).await;
    Ok(Some(solved))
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

/// Whether `hole` is one its rule decides (a node's, a binding's): one
/// value in every order.
#[waits]
fn decided_by_its_rule<'w, 'b>(hole: Cell, world: &'w Elaborating<'b>) -> bool {
    entry_of(hole, world).await.stands.decided_by_its_rule()
}
