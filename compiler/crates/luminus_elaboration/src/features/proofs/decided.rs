//! Decided holes (`language/proofs.md`, Decided holes, Decided
//! arithmetic): the third of the language's ways of finding what the
//! source leaves out (`language/syntax.md`, What is left out), after
//! tokens and a type's one value.
//!
//! - **An item for each hole asked for at a type.** The question that
//!   asks for a hole the source leaves out, a binder a call leaves out or
//!   a `_` (`Stands::LeftOut`), or the branch of a proof by cases, at a
//!   type posts its `Decide` (`holes.rs`), with the type as that question
//!   reads it (`tokens.rs`, `Request`). The goal is the hole's own type,
//!   as unification wrote it where the hole stands, under the refinements
//!   there; but a judgment a definition states, `NoSize(T)`, which that
//!   type may hold unfolded at its weak head, is read off the type the
//!   question asked. An action of the third stage, it runs once nothing
//!   else in its attempt can move.
//! - **It reads, and waits.** It reads the goal with the checker's
//!   reader, which waits on every hole the type holds until it is told.
//!   Where the type is no goal and has one value a term builds, the hole
//!   is that value (`one_value.rs`); of a goal, any proof is it. A
//!   type the checker does not read as a goal a `decided` term proves, of
//!   decided arithmetic or a judgment read off a type, is none of this
//!   stage's (`luminus_checker::reads_a_goal`).
//! - **It writes what it found.** The goal is closed over the locals it
//!   reads as a `decided` term holds it (`closed`): a function type of a
//!   binder for each local, then one for each hypothesis, to the type.
//!   Every variable of the scope that stands for itself is a hypothesis
//!   at first. The checker reads that goal (`luminus_checker::goal_read`)
//!   as its check of the term reads it: into a problem, which
//!   `luminus_decide` searches for a certificate, or, for a judgment, by
//!   the walk of the type with the hypotheses as its facts, which is its
//!   decision and needs no certificate. The hypotheses the certificate or
//!   the walk names are kept, and the goal written and read again until
//!   each kept one is named, as the check requires. The term is the
//!   `decided` term applied to the locals and the hypotheses; the checker
//!   checks it at the hole's type, which checks the certificate by
//!   lookups, and the hole is told it, in a trial. A proof's value is one
//!   nothing opens, which no walk writes back as a term, so the hole is
//!   told the term and not required to equal it: where something else
//!   decided it too, the trial is kept where the two are one, as two
//!   proofs of one proposition are, and given up where they part, as two
//!   values of a judgment may.
//! - **The deciders, in turn.** The arithmetic, or the walk of a
//!   judgment; then, of a proposition or a judgment, the closure of the
//!   equations in scope (`closure.rs`), which decides any goal by a
//!   contradiction and gives the arithmetic the equations of numbers it
//!   proves; then the arithmetic again with those and with what the views
//!   state (`views.rs`), or the judgment again with each fact of function
//!   type applied at the parts its result matches (`facts_applied.rs`);
//!   then cases (`cases.rs`).
//! - **Not proved.** A goal none of them proves posts `NotProved`, an
//!   action of the last stage, whose run reads the hole's settled value
//!   once every other choice is taken: where it leads to no value, nothing
//!   decided the hole, and the goal is said at the node it was left out
//!   at, under the code of
//!   the procedure its goal asks (`language/proofs.md`, Decided holes,
//!   Failure; `Procedure`): LUS3001 for arithmetic, with LUS3008 where the
//!   values found break a product; LUS3002 for an equation or a difference
//!   of values the arithmetic does not read; the code of a judgment, and
//!   LUS3006 for a goal of arithmetic that reads a `depth`; and
//!   LUS2015 for what a number written at an integer type owes, that it
//!   fits (`language/values.md`, Literals). Past the search's budget, the
//!   goal is refused as stopped. Where the closure met what a procedure
//!   not written yet would decide (`Closing::Shared`, `unwritten`), the
//!   goal is counted apart under its name: no verdict of the language.
//!
//! Time: the writing of the goal, the hypotheses and the types of the
//! locals twice, their reading and the search, again for each round that
//! drops a hypothesis, each dropping one at least; where that does not
//! prove it, the closure, the views or the facts applied, the search once
//! more, and a split. Space: the goal written.

use luminus_checker::certificate::refutes;
use luminus_checker::{
    GoalRead, Procedure, Reader, SolutionNode, Wrong, goal_read, judgment_goal, reads_a_goal,
    value_at,
};
use luminus_decide::{Answer, broken, decide};
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Hole, Refusal, Stage, Until, ask, attempt,
    indices, known_by, post, region, settled, tell, waits,
};
use luminus_terms::{Binder, Default, Form, Judgment, Kind, Term};

use crate::Elaborating;
use crate::features::proofs::closure::Closing;
use crate::features::tokens::Request;
use crate::holes::{HoleDescription, Stands, entry};
use crate::rename::Unifying;
use luminus_structures::Handle;
use luminus_syntax::NodeKind;

/// The stage of decided holes: the third of the language's ways of
/// finding what the source leaves out.
pub(crate) const DECIDED: Stage = Stage(3);

/// The operations on the words of its numbers the search of one goal
/// makes (`luminus_decide`, `simplex.rs`, `Tableau::operations`), the
/// default of today's limits: past it, the goal is refused as stopped.
const OPERATIONS: u64 = 1 << 26;

/// That a hole the source leaves out is decided where its type is a goal:
/// an action of the third stage, posted by the question that asks for it
/// at a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Decide(pub(crate) Handle<Request>);

impl Action for Decide {
    type Owner = super::Proofs;
}

impl<'b> Choice<Elaborating<'b>> for Decide {
    const STAGE: Stage = DECIDED;
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        Some(world.requests.get(self.0).hole)
    }
}

/// The hole of `action` decided, where its type is a goal of decided
/// arithmetic the search refutes, or a judgment whose walk holds.
#[waits]
pub(crate) fn decided<'w, 'b>(
    action: Decide,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let Request {
        hole: cell,
        type_: asked_type,
    } = *world.requests.get(action.0);
    let hole = entry(cell, world).await;
    let Some(type_) = hole.type_ else {
        return Ok(());
    };
    let checker = &world.world;
    let member = checker.scope_member(hole.scope);
    let fault = move |()| checker.member_fault(member, Wrong::Malformed);
    let depth = checker.scope_depth(hole.scope);
    let type_term = mention(world, type_, depth).map_err(fault)?;
    let asked = checker.asked_at(hole.scope, type_term);
    // The goal is the hole's type, as unification wrote it where the hole
    // stands; a judgment a definition states, `NoSize(T)`, is read off
    // the type as its question asked it, before it unfolds.
    let written = value_at(asked, type_term, checker).await?;
    let goal = {
        let (under, _) = checker.scope_parts(hole.scope);
        let reader = Reader::of(checker, under).in_run(region().await);
        let judged = move |value| judgment_goal(reader, value);
        let fault = move |wrong| checker.member_fault(member, wrong);
        let written_states = judged(written).await.map_err(fault)?.is_some();
        match written_states || judged(asked_type).await.map_err(fault)?.is_none() {
            true => written,
            false => asked_type,
        }
    };
    let refined = written_out(world, hole).await?;
    let of_a_goal = reads_a_goal(asked, goal, checker).await?;
    // A type of one value is that value; of a goal, any proof is.
    if !of_a_goal
        && crate::features::proofs::one_value::one_value((cell, hole, goal), acting, world).await?
    {
        return Ok(());
    }
    let arithmetic = match of_a_goal {
        true => searched(world, (cell, hole, goal), (refined, Array::new())).await?,
        false => Searched::NotOfIt,
    };
    let term = match arithmetic {
        Searched::Proved(term) => term,
        Searched::NoTerm => return Ok(()),
        Searched::Unproved(_) | Searched::NotOfIt => {
            let (under, _) = checker.scope_parts(hole.scope);
            let reader = Reader::of(checker, under).in_run(region().await);
            let proposition = reader
                .is_proposition(goal)
                .await
                .map_err(|wrong| checker.member_fault(member, wrong))?;
            let unproved = match arithmetic {
                Searched::Unproved(unproof) => Some(unproof),
                _ => None,
            };
            // A judgment is decided by a contradiction in scope too.
            let closing = match proposition || of_a_goal {
                true => {
                    let share = unproved.map(|_| asked);
                    crate::features::proofs::closure::proved(
                        world,
                        (cell, hole),
                        (goal, share),
                        refined,
                    )
                    .await?
                }
                false => Closing::Shared {
                    given: Array::new(),
                    waits_on: (Array::new(), 0),
                    of_equality: false,
                    unwritten: None,
                },
            };
            // The arithmetic again, with the facts the checker states: the
            // equations of numbers the closure proves, and what the views
            // say of the numbers read and of the relations in scope.
            let (again, waits_on, unproved) = match closing {
                Closing::Proof(term) => (Searched::Proved(term), (Array::new(), 0), unproved),
                Closing::Shared {
                    given: shared,
                    waits_on,
                    of_equality,
                    unwritten,
                } => {
                    // A goal the arithmetic does not read is one of decided
                    // equality where the closure reads it so; one the
                    // closure leaves to a procedure not written yet is no
                    // verdict of the language.
                    let unproved = match (unwritten, unproved, of_equality) {
                        (Some(form), _, _) => Some(Unproof::Unwritten(form)),
                        (None, None, true) => Some(Unproof::NotDecided(Procedure::Equality)),
                        (None, unproved, _) => unproved,
                    };
                    let given = match arithmetic {
                        Searched::Unproved(Unproof::NotDecided(Procedure::Judgment(_))) => {
                            let applied = crate::features::proofs::facts_applied::applied(
                                world,
                                (cell, hole),
                                (goal, refined),
                            )
                            .await?;
                            shared.extended(applied.read(world).iter().copied(), world)
                        }
                        Searched::Unproved(_) => {
                            let in_scope =
                                crate::features::proofs::hypothesis::in_scope(world, hole).await?;
                            let viewed = crate::features::proofs::views::facts(
                                world,
                                (cell, hole),
                                (goal, refined),
                                in_scope,
                            )
                            .await?;
                            shared.extended(viewed.read(world).iter().copied(), world)
                        }
                        _ => shared,
                    };
                    match (given.is_empty(), arithmetic) {
                        (false, Searched::Unproved(_)) => (
                            searched(world, (cell, hole, goal), (refined, given)).await?,
                            waits_on,
                            unproved,
                        ),
                        _ => (arithmetic, waits_on, unproved),
                    }
                }
            };
            // Cases, on the first variable a value read waits on a `match`
            // on, in a trial with the holes of its branches. Numbers that
            // wait on several are split only after the bounds of each
            // atom, which are not written yet.
            let (waits_on, of_values) = waits_on;
            let splits = of_values > 0 || waits_on.len() == 1;
            if !matches!(again, Searched::Proved(_)) && splits {
                let level = waits_on.read(world)[0];
                let split =
                    crate::features::proofs::cases::split((cell, hole, goal), level, acting, world);
                if attempt(acting, split).await.is_ok() {
                    return Ok(());
                }
            }
            match (again, unproved) {
                (Searched::Proved(term), _) => term,
                (_, Some(why @ Unproof::Unwritten(_)))
                | (Searched::Unproved(why), _)
                | (_, Some(why)) => {
                    let unproved = world.unproved.intern(Unproved { hole: cell, why });
                    post(NotProved(unproved)).await;
                    return Ok(());
                }
                (Searched::NoTerm | Searched::NotOfIt, None) => return Ok(()),
            }
        }
    };
    let at = checker.asked_at(hole.scope, term).expecting(Some(goal));
    ask(checker.check(at)).await?;
    // Where something else decided the hole too, the trial is kept where
    // the two are one, and given up where they part.
    let _ = attempt(acting, told((cell, hole.scope, term), acting, world)).await;
    Ok(())
}

/// What the search of a goal of arithmetic, or the walk of a judgment,
/// found.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Searched {
    /// The `decided` term, applied to the locals and the hypotheses.
    Proved(Term),
    /// Not proved, for this reason.
    Unproved(Unproof),
    /// The walks write no term of the goal.
    NoTerm,
    /// The goal is none of arithmetic or of a judgment.
    NotOfIt,
}

/// The goal of the hole `cell`, of arithmetic or a judgment, searched:
/// its `decided` term, with the hypotheses the certificate or the walk
/// names.
#[waits]
pub(crate) fn searched<'w, 'b>(
    world: &'w Elaborating<'b>,
    (cell, hole, goal): (Hole, HoleDescription, luminus_checker::Value),
    (refined, given): (Array<bool>, Array<Hypothesis>),
) -> Result<Searched, Refusal> {
    let checker = &world.world;
    let member = checker.scope_member(hole.scope);
    let fault = move |()| checker.member_fault(member, Wrong::Malformed);
    let depth = checker.scope_depth(hole.scope);
    // Every variable that stands for itself is a hypothesis at first.
    let candidates = Array::of(
        (0..depth)
            .filter(|&place| !refined.read(world)[place as usize])
            .map(Hypothesis::Place)
            .chain(given.read(world).iter().copied()),
        world,
    );
    let mut used = candidates;
    let mut first = true;
    let found = loop {
        let Some((closed, locals, kept)) =
            closed(world, (cell, hole, goal), (refined, used)).await?
        else {
            return Ok(Searched::NoTerm);
        };
        used = kept;
        let searched = {
            let asked = checker.asked_at(hole.scope, closed);
            let Some(read) = goal_read(asked, (closed, locals.len() as u32), checker).await? else {
                return Ok(Searched::NoTerm);
            };
            match read {
                GoalRead::Arithmetic(read) => {
                    let mut budget = OPERATIONS;
                    match decide(read.problem(), &mut budget) {
                        Answer::Refuted(certificate) => {
                            match refutes(read.problem(), &certificate) {
                                Ok(named) => Ok((
                                    Array::of(read.named(&named), world),
                                    Array::of(certificate.to_words(), world),
                                )),
                                Err(_) => Err(Unproof::Refuted),
                            }
                        }
                        Answer::Holds(values) => Err(Unproof::NotDecided(
                            match (read.reads_depth(), broken(read.problem(), &values)) {
                                (true, _) => Procedure::Judgment(Judgment::Depth),
                                (false, true) => Procedure::Products,
                                (false, false) => Procedure::Arithmetic,
                            },
                        )),
                        Answer::Stopped => Err(Unproof::Bound),
                    }
                }
                GoalRead::Judgment {
                    holds: true, read, ..
                } => Ok((Array::of(read, world), Array::new())),
                GoalRead::Judgment {
                    judgment,
                    holds: false,
                    ..
                } => Err(Unproof::NotDecided(Procedure::Judgment(judgment))),
            }
        };
        let (named, words) = match searched {
            Ok(found) => found,
            // The hypotheses the certificate named alone are refuted as
            // they were with the others.
            Err(_) if !first => return Err(fault(())),
            Err(why) => return Ok(Searched::Unproved(why)),
        };
        if named.len() == used.len() {
            break (closed, locals, words);
        }
        first = false;
        let kept = used.read(world);
        used = Array::of(named.read(world).iter().map(|&place| kept[place]), world);
    };
    let (closed, locals, words) = found;
    let term = applied(world, (closed, depth, words.read(world)), (locals, used)).map_err(fault)?;
    Ok(Searched::Proved(term))
}

/// The hole `cell` told `term`, written at `scope`: a proof of its goal,
/// which a proposition is, so no rule reads it by its head
/// (`SolutionNode::Whole`).
#[waits]
fn told<'w, 'b>(
    (cell, scope, term): (Hole, luminus_checker::Scope, Term),
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    tell(
        acting,
        cell,
        checker.solved(SolutionNode::Whole(
            checker.solved(SolutionNode::Scoped(term, scope)),
        )),
    )
    .await;
    Ok(())
}

/// That a goal no decider proves is refused where nothing decided its
/// hole: a choice after every other, which reads the hole settled by its
/// own stage, so "not known" says no other choice gave it a value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct NotProved(pub(crate) Handle<Unproved>);

/// What a `NotProved` carries: the hole and why its goal was not proved.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Unproved {
    pub(crate) hole: Hole,
    pub(crate) why: Unproof,
}

/// Why no decider proved a goal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub(crate) enum Unproof {
    /// Its procedure does not decide it (`Procedure`).
    NotDecided(Procedure),
    /// The closure met what a procedure not written yet would decide:
    /// no verdict of the language, counted apart by its name.
    Unwritten(&'static str),
    /// The search went past its budget.
    Bound,
    /// The certificate the search found is refuted by its check.
    Refuted,
}

impl Unproof {
    /// What is said of it.
    fn wrong(self) -> Wrong {
        match self {
            Unproof::NotDecided(procedure) => Wrong::NotDecided(procedure),
            Unproof::Unwritten(form) => Wrong::Unwritten(form),
            Unproof::Bound => Wrong::Bound,
            Unproof::Refuted => Wrong::Malformed,
        }
    }
}

impl Action for NotProved {
    type Owner = super::Proofs;
}

/// The stage of `NotProved`: after every other choice, the value a node's
/// question says among them.
pub(crate) const NOT_PROVED: Stage = Stage(12);

impl<'b> Choice<Elaborating<'b>> for NotProved {
    const STAGE: Stage = NOT_PROVED;
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        Some(world.unproved.get(self.0).hole)
    }
}

/// The goal of the hole of `action`, which no decider proved, refused
/// with its wrong at the node it was left out at, where nothing decided
/// the hole.
#[waits]
pub(crate) fn not_proved<'w, 'b>(
    action: NotProved,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let Unproved { hole: cell, why } = *world.unproved.get(action.0);
    let read = settled::<luminus_checker::Solved>(acting, cell);
    if known_by(acting, Until::choice(action), read)
        .await
        .is_some()
    {
        return Ok(());
    }
    let hole = entry(cell, world).await;
    let checker = &world.world;
    let member = checker.scope_member(hole.scope);
    let (stands, place) = world.made_at(hole.stands);
    // What a number written at an integer type owes is that it fits
    // (`language/values.md`, Literals): LUS2015 where it does not.
    let wrong = match stands {
        Stands::LeftOut {
            statement, node, ..
        } if world.syntax.statements[statement as usize].kind(node) == NodeKind::Number => {
            Wrong::DoesNotFit
        }
        _ => why.wrong(),
    };
    Err(match place {
        Some(place) => checker.node_fault(member, place, wrong),
        None => checker.member_fault(member, wrong),
    })
}

/// The mention of `hole` at its scope, `depth` variables deep.
pub(crate) fn mention(world: &Elaborating<'_>, hole: Hole, depth: u32) -> Result<Term, ()> {
    let renaming: Vec<u32> = (0..depth).rev().collect();
    world
        .world
        .growing()
        .unknown(depth, hole, &renaming)
        .map_err(|_| ())
}

/// Which places of the scope of `hole` are written through: those a
/// binding defines (form C, `luminus_checker`, `World::scope_defined`),
/// whose definition the writing walk opens where it meets the variable
/// (`Reader::definition_through`), and those that stand for a value other
/// than their variable where the hole stands, as the refinements of the
/// scope decide; but a proof, which is read by its type alone whatever
/// its value. A value is read at its weak head. O(the scope).
#[waits]
fn written_out<'w, 'b>(
    world: &'w Elaborating<'b>,
    hole: HoleDescription,
) -> Result<Array<bool>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let values = reader.region.freeze(
        &reader
            .store()
            .environment_values(checker.scope_environment(hole.scope)),
    );
    let types = reader.region.freeze(&checker.types_of(reader.context));
    let defined = reader.region.freeze(&checker.scope_defined(hole.scope));
    let mut left_out = Array::new();
    for place in indices(0..values.len()) {
        let value = reader.weak_head(values[place]).await.map_err(fault)?;
        let stands = reader.store().variable_level(value) == Some(place as u32)
            && defined.get(place) != Some(&true);
        let kept = stands || reader.is_proposition(types[place]).await.map_err(fault)?;
        left_out = left_out.with(!kept, world);
    }
    Ok(left_out)
}

/// The goal of the hole `cell`, closed over the variables of its scope
/// it reads as a `decided` term holds it: a binder for each local, then
/// one for each of `hypotheses`, places of the scope, each of the type of
/// its variable, and the type `goal` as the result; the places of the
/// locals, in the order of their binders; and of the hypotheses kept. None where the walks write no
/// term of one of them.
///
/// Each is written as it reads where the hole stands: a place a binding
/// gives a value, or the refinements of the scope decide, is written
/// through (`refined`), and is no local. The locals are the places the
/// goal, the hypotheses and the types of the locals name, each after the
/// locals its type names and else in the order of the scope: a
/// refinement may give a place a value that names a variable bound after
/// it, as a branch gives the subject of a `match` the fields it binds.
/// Each is written twice: once where every place stands at its own
/// binder, to find what it names, then over the locals.
#[waits]
fn closed<'w, 'b>(
    world: &'w Elaborating<'b>,
    (cell, hole, goal): (Hole, HoleDescription, luminus_checker::Value),
    (refined, hypotheses): (Array<bool>, Array<Hypothesis>),
) -> Result<Option<(Term, Array<u32>, Array<Hypothesis>)>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let writing = Unifying::writing(reader, world);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let depth = checker.scope_depth(hole.scope);
    let store = reader.store();
    let variables = reader.region.freeze(
        &(0..depth)
            .map(|place| store.variable(place))
            .collect::<Vec<luminus_checker::Value>>(),
    );
    let types = reader.region.freeze(&checker.types_of(reader.context));
    let Some(scoped) = writing.invert((variables, refined.read(world)), depth, cell) else {
        return Ok(None);
    };
    // What the goal and the hypotheses name, then what the type of each
    // local named names, each local's once.
    let mut named: Array<bool> = Array::of((0..depth).map(|_| false), world);
    let mut pending: Array<u32> = Array::new();
    let mut before: Array<(u32, u32)> = Array::new();
    // A hypothesis whose type the walks write no term of is none the
    // proof can read: it is dropped.
    let mut kept: Array<Hypothesis> = Array::new();
    let mut next = 0;
    let read = hypotheses.len() + 1;
    loop {
        let (value, of, hypothesis) = match next {
            at if at < read - 1 => {
                let hypothesis = hypotheses.read(world)[at];
                (hypothesis.type_(types), None, Some(hypothesis))
            }
            at if at == read - 1 => (goal, None, None),
            at if at - read < pending.len() => {
                let place = pending.read(world)[at - read];
                (types[place as usize], Some(place), None)
            }
            _ => break,
        };
        next += 1;
        let written = writing
            .rename(value, scoped.under(depth))
            .await
            .map_err(fault)?;
        let term = match (written, hypothesis) {
            (Ok(term), Some(hypothesis)) => {
                kept = kept.with(hypothesis, world);
                term
            }
            (Ok(term), None) => term,
            (Err(_), Some(_)) => continue,
            (Err(_), None) => return Ok(None),
        };
        for place in places_named(world, term, depth) {
            if let Some(of) = of {
                before = before.with((place, of), world);
            }
            if !named.read(world)[place as usize] {
                named = Array::of(
                    named
                        .read(world)
                        .iter()
                        .enumerate()
                        .map(|(at, &marked)| marked || at == place as usize),
                    world,
                );
                pending = pending.with(place, world);
            }
        }
    }
    let Some(locals) = ordered(named.read(world), before.read(world)) else {
        return Ok(None);
    };
    let locals = Array::of(locals, world);
    let over = reader.region.freeze(
        &locals
            .read(world)
            .iter()
            .map(|&place| variables[place as usize])
            .collect::<Vec<luminus_checker::Value>>(),
    );
    let Some(inversion) = writing.invert((over, &[]), depth, cell) else {
        return Ok(None);
    };
    let mut binders: Array<Binder> = Array::new();
    let count = locals.len() + kept.len();
    for at in indices(0..count) {
        let type_ = match at.checked_sub(locals.len()) {
            None => types[locals.read(world)[at] as usize],
            Some(hypothesis) => kept.read(world)[hypothesis].type_(types),
        };
        let under = inversion.under(at as u32);
        let Ok(type_) = writing.rename(type_, under).await.map_err(fault)? else {
            return Ok(None);
        };
        binders = binders.with(
            Binder {
                type_,
                name: None,
                mark: None,
                constant: false,
                default: Default::Written,
            },
            world,
        );
    }
    let under = inversion.under(count as u32);
    let Ok(result) = writing.rename(goal, under).await.map_err(fault)? else {
        return Ok(None);
    };
    let closed = checker
        .growing()
        .function_type(Kind::Erased, binders.read(world), result);
    Ok(Some((closed, locals, kept)))
}

/// The places of the scope `term` names, written under `depth` binders,
/// one for each place: each variable bound outside it, once, in order.
/// O(the nodes of `term` that name a variable bound outside them).
fn places_named(world: &Elaborating<'_>, term: Term, depth: u32) -> Vec<u32> {
    let written = world.world.growing();
    let mut found = Vec::new();
    let mut stack = vec![(term, 0u32)];
    while let Some((term, under)) = stack.pop() {
        if written.free_range(term) <= under {
            continue;
        }
        let mut name = |index: u32| {
            if let Some(outside) = index.checked_sub(under)
                && outside < depth
            {
                found.push(depth - 1 - outside);
            }
        };
        match written.form(term) {
            Form::Variable(index) => name(index),
            Form::Unknown { renaming, .. } => renaming.iter().for_each(&mut name),
            form => form.parts(|branch| written.branch_form(branch), &mut |part, inner| {
                stack.push((part, under + inner))
            }),
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// The places `named` marks, each after the places `before` says it
/// names (`(named, by)`), and else in the order of the scope; none where
/// two name each other. O(the places times the pairs).
fn ordered(named: &[bool], before: &[(u32, u32)]) -> Option<Vec<u32>> {
    let mut placed = vec![false; named.len()];
    let mut order = Vec::new();
    let wanted = named.iter().filter(|&&named| named).count();
    while order.len() < wanted {
        let ready = (0..named.len()).find(|&place| {
            named[place]
                && !placed[place]
                && before.iter().all(|&(first, by)| {
                    by as usize != place || placed[first as usize] || first as usize == place
                })
        })?;
        placed[ready] = true;
        order.push(ready as u32);
    }
    Some(order)
}

/// The `decided` term of `closed` with the certificate `words`, applied to
/// the variables of `locals`, places of a scope of `depth` variables, and
/// to the proofs of `hypotheses`.
fn applied(
    world: &Elaborating<'_>,
    (closed, depth, words): (Term, u32, &[u32]),
    (locals, hypotheses): (Array<u32>, Array<Hypothesis>),
) -> Result<Term, ()> {
    let written = world.world.growing();
    let decided = written.decided(closed, locals.len() as u32, words);
    let variable = |place: u32| written.variable(depth, depth - 1 - place).map_err(|_| ());
    let arguments = locals
        .read(world)
        .iter()
        .map(|&place| variable(place))
        .chain(
            hypotheses
                .read(world)
                .iter()
                .map(|hypothesis| match *hypothesis {
                    Hypothesis::Place(place) => variable(place),
                    Hypothesis::Given(proof, _) => Ok(proof),
                }),
        )
        .collect::<Result<Vec<Term>, ()>>()?;
    Ok(written.application(decided, &arguments))
}

/// A hypothesis of a goal of arithmetic or of a judgment.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Hypothesis {
    /// The variable of a place of the scope, of its type.
    Place(u32),
    /// A proof another decision wrote at the scope, of the type: an
    /// equation the closure proves (`closure.rs`, `shared`).
    Given(Term, luminus_checker::Value),
}

impl Hypothesis {
    /// Its type, the types of the places of the scope being `types`.
    fn type_(self, types: &[luminus_checker::Value]) -> luminus_checker::Value {
        match self {
            Hypothesis::Place(place) => types[place as usize],
            Hypothesis::Given(_, type_) => type_,
        }
    }
}
