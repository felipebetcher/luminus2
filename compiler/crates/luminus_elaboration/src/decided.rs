//! Decided holes (`language/proofs.md`, Decided holes, Decided
//! arithmetic): the third of the language's ways of finding what the
//! source leaves out (`language/syntax.md`, What is left out), after
//! tokens and a type's one value.
//!
//! - **An item for each hole asked for at a type.** The question that
//!   asks for a hole the source leaves out, a binder a call leaves out or
//!   a `_` (`Stands::LeftOut`), at a type posts its `Decide` (`holes.rs`):
//!   that question tells the hole's type. An action of the third stage,
//!   it runs once nothing else in its attempt can move.
//! - **It reads, and waits.** It reads the hole's type with the checker's
//!   reader, which waits on every hole the type holds until it is told. A
//!   type the checker does not read as a goal of decided arithmetic is
//!   none of this stage's (`luminus_checker::reads_a_goal`).
//! - **It writes what it found.** The goal is closed over the locals it
//!   reads as a `decided` term holds it (`closed`): a function type of a
//!   binder for each local, then one for each hypothesis, to the type.
//!   Every variable of the scope that stands for itself is a hypothesis
//!   at first. The checker reads that goal into a problem
//!   (`luminus_checker::goal_read`), the one reading its check of the term
//!   reads, `luminus_decide` searches it, and the hypotheses the
//!   certificate names are kept and the goal written and searched again
//!   until each kept one is named, as the check requires. The term is the
//!   `decided` term applied to the locals and the hypotheses; the checker
//!   checks it at the hole's type, which checks the certificate by
//!   lookups, and the hole is told it. A proof's value is one nothing
//!   opens, so the hole is told the term and not required to equal it:
//!   where something else decided it too, two proofs of one proposition
//!   convert.
//! - **Not proved.** A goal the search does not refute reads the hole's
//!   settled value: where it leads to no value once nothing is left to
//!   choose or freeze, the goal is refused at the node it was left out
//!   at; past the search's budget, as stopped.
//!
//! Time: the writing of the goal, the hypotheses and the types of the
//! locals twice, their reading and the search, again for each round that
//! drops a hypothesis, each dropping one at least. Space: the goal
//! written.

use luminus_checker::certificate::refutes;
use luminus_checker::{Reader, Solution, Wrong, goal_read, reads_a_goal, value_at};
use luminus_decide::{Answer, decide};
use luminus_rules::{
    Acting, Action, Array, Cell, Refusal, Stage, Value, ValueId, ask, fill, indices, region,
    settled_value, waits,
};
use luminus_terms::{Binder, Default, Form, Kind, Term};

use crate::Elaborating;
use crate::holes::{Hole, entry};
use crate::rename::Unifying;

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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Decide(pub(crate) Cell);

impl Value for Decide {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Decide {
        Decide(Cell::of(id))
    }
}

impl Action for Decide {
    type Owner = crate::forms::Forms;
    fn stage(self) -> Stage {
        DECIDED
    }
}

/// The hole of `action` decided, where its type is a goal of decided
/// arithmetic the search refutes.
#[waits]
pub(crate) fn decided<'w, 'b>(
    action: Decide,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let cell = action.0;
    let Some(hole) = entry(cell, world).await else {
        return Ok(());
    };
    let Some(type_) = hole.type_ else {
        return Ok(());
    };
    let checker = &world.world;
    let member = checker.scope_member(hole.scope);
    let fault = move |()| checker.member_fault(member, Wrong::Malformed);
    let depth = checker.scope_depth(hole.scope);
    let type_term = mention(world, type_, depth).map_err(fault)?;
    let asked = checker.asked_at(hole.scope, type_term);
    let goal = value_at(asked, type_term, checker).await?;
    if !reads_a_goal(asked, goal, checker).await? {
        return Ok(());
    }
    // Every variable that stands for itself is a hypothesis at first.
    let refined = written_out(world, hole).await?;
    let candidates = Array::of(
        (0..depth).filter(|&place| !refined.read(world)[place as usize]),
        world,
    );
    let mut used = candidates;
    let mut first = true;
    let found = loop {
        let Some((closed, locals)) = closed(world, (cell, hole, goal), (refined, used)).await?
        else {
            return Ok(());
        };
        let searched = {
            let asked = checker.asked_at(hole.scope, closed);
            let Some(read) = goal_read(asked, (closed, locals.len() as u32), checker).await? else {
                return Ok(());
            };
            let mut budget = OPERATIONS;
            match decide(read.problem(), &mut budget) {
                Answer::Refuted(certificate) => match refutes(read.problem(), &certificate) {
                    Ok(named) => Ok((
                        Array::of(read.named(&named), world),
                        Array::of(certificate.to_words(), world),
                    )),
                    Err(_) => Err(Wrong::Malformed),
                },
                Answer::Holds(_) => Err(Wrong::DoesNotFollow),
                Answer::Stopped => Err(Wrong::Bound),
            }
        };
        let (named, words) = match searched {
            Ok(found) => found,
            // The hypotheses the certificate named alone are refuted as
            // they were with the others.
            Err(_) if !first => return Err(fault(())),
            Err(wrong) => return not_proved((cell, hole), wrong, acting, world).await,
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
    let at = checker.asked_at(hole.scope, term).expecting(Some(goal));
    ask(checker.check(at)).await?;
    fill(
        acting,
        cell,
        checker.solved(Solution::Scoped(term, hole.scope)),
    )
    .await;
    Ok(())
}

/// A goal the search does not refute: where nothing else decides the
/// hole, once nothing is left to choose or freeze, it is refused with
/// `wrong` at the node it was left out at.
#[waits]
fn not_proved<'w, 'b>(
    (cell, hole): (Cell, Hole),
    wrong: Wrong,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let Some(settled) = cell.hole() else {
        return Ok(());
    };
    let decided: Option<luminus_checker::Solved> = settled_value(acting, settled).await;
    if decided.is_some() {
        return Ok(());
    }
    let checker = &world.world;
    let member = checker.scope_member(hole.scope);
    Err(match world.made_at(hole.stands).1 {
        Some(place) => checker.node_fault(member, place, wrong),
        None => checker.member_fault(member, wrong),
    })
}

/// The mention of `hole` at its scope, `depth` variables deep.
fn mention(world: &Elaborating<'_>, hole: Cell, depth: u32) -> Result<Term, ()> {
    let renaming: Vec<u32> = (0..depth).rev().collect();
    world
        .world
        .growing()
        .unknown(depth, hole, &renaming)
        .map_err(|_| ())
}

/// Which places of the scope of `hole` stand for a value other than
/// their variable where the hole stands: one a binding gives, or one the
/// refinements of the scope decide. Each is read at its weak head, which
/// waits on the hole of what a binding gives until the binding is
/// checked. O(the scope).
#[waits]
fn written_out<'w, 'b>(world: &'w Elaborating<'b>, hole: Hole) -> Result<Array<bool>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let values = reader.region.freeze(
        &reader
            .store()
            .environment_values(checker.scope_environment(hole.scope)),
    );
    let mut left_out = Array::new();
    for place in indices(0..values.len()) {
        let value = reader
            .weak_head(values[place])
            .await
            .map_err(|wrong| checker.member_fault(member, wrong))?;
        let kept = reader.store().variable_level(value) == Some(place as u32);
        left_out = left_out.with(!kept, world);
    }
    Ok(left_out)
}

/// The goal of the hole `cell`, closed over the variables of its scope
/// it reads as a `decided` term holds it: a binder for each local, then
/// one for each of `hypotheses`, places of the scope, each of the type of
/// its variable, and the type `goal` as the result; and the places of the
/// locals, in the order of their binders. None where the walks write no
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
    (cell, hole, goal): (Cell, Hole, luminus_checker::Value),
    (refined, hypotheses): (Array<bool>, Array<u32>),
) -> Result<Option<(Term, Array<u32>)>, Refusal> {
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
    let mut next = 0;
    let read = hypotheses.len() + 1;
    loop {
        let (value, of) = match next {
            at if at < read - 1 => (types[hypotheses.read(world)[at] as usize], None),
            at if at == read - 1 => (goal, None),
            at if at - read < pending.len() => {
                let place = pending.read(world)[at - read];
                (types[place as usize], Some(place))
            }
            _ => break,
        };
        next += 1;
        let Ok(term) = writing
            .rename(value, scoped.under(depth))
            .await
            .map_err(fault)?
        else {
            return Ok(None);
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
    let count = locals.len() + hypotheses.len();
    for at in indices(0..count) {
        let place = match at.checked_sub(locals.len()) {
            None => locals.read(world)[at],
            Some(hypothesis) => hypotheses.read(world)[hypothesis],
        };
        let under = inversion.under(at as u32);
        let Ok(type_) = writing
            .rename(types[place as usize], under)
            .await
            .map_err(fault)?
        else {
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
    Ok(Some((closed, locals)))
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
/// the variables of `locals` and of `hypotheses`, places of a scope of
/// `depth` variables.
fn applied(
    world: &Elaborating<'_>,
    (closed, depth, words): (Term, u32, &[u32]),
    (locals, hypotheses): (Array<u32>, Array<u32>),
) -> Result<Term, ()> {
    let written = world.world.growing();
    let decided = written.decided(closed, locals.len() as u32, words);
    let arguments = locals
        .read(world)
        .iter()
        .chain(hypotheses.read(world))
        .map(|&place| written.variable(depth, depth - 1 - place).map_err(|_| ()))
        .collect::<Result<Vec<Term>, ()>>()?;
    Ok(written.application(decided, &arguments))
}
