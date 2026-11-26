//! Proof by cases (`language/proofs.md`, Decided holes, Cases): a decided
//! hole that neither the arithmetic nor the closure decides, whose goal or
//! hypotheses wait on a `match` stuck on a variable of its scope, is the
//! `match` on that variable, each branch a hole of its own.
//!
//! - **Which variable.** The first a value the closure read waits on a
//!   `match` on (`closure.rs`, `waited_on`): its reading reads the goal and
//!   the hypotheses at their weak heads, and the atoms of the arithmetic
//!   opened a step at a time. A value that is no number goes first; numbers
//!   that wait on several variables are split only after the bounds of
//!   each atom (not written yet), as ten independent cases of three would
//!   be 3^10 branches.
//! - **Each branch is a hole** of the branch's scope (`Stands::Case`), the
//!   body of the branch of each constructor the unification of `match`
//!   leaves (`luminus_checker::branching`): the checker's check of the
//!   `match` asks each at the motive at the constructor, where the goal and
//!   the hypotheses that wait on the variable compute, and that question
//!   posts its decided hole (`holes.rs`), which asks the deciders again,
//!   cases among them. So the deciders of a branch are those of any hole,
//!   written once, and a branch waits on what it reads as any hole does.
//! - **What is split again.** A field a split gives is split again only at
//!   a type of another former than the splits it comes from, so the splits
//!   are those of the terms of the problem and of what their constructors
//!   hold, not of what a recursion unfolds to.
//! - **The term** is the `match` on the variable, at the motive that is the
//!   goal written with the variable as the scrutinee, each branch the
//!   mention of its hole. It is told the hole in a trial with the holes it makes:
//!   given up, they go with it.
//! - **Not written yet**: a `match` stuck on a value that is no variable,
//!   taken over by a new one; a `type` with indices, whose branches state
//!   hypotheses; the bounds of an atom before the product of its cases.
//!
//! Time: for each constructor, its branching and a hole; the check of the
//! `match`. Space: the term and a hole for each branch.

use luminus_checker::{Branching, Former, Reader, SolutionNode, Wrong, branching, taken_former};
use luminus_rules::{Acting, Array, Hole, Refusal, ask, indices, region, tell, waits};
use luminus_terms::Term;

use crate::Elaborating;
use crate::holes::{HoleDescription, Stands, TypeOfHole, made};
use crate::rename::Unifying;

/// The hole `cell`, of the goal `goal`, told the `match` on the variable at
/// `level` of its scope, each branch a hole of its own. Refused where the
/// variable is no value of a `type` this split reads, or where it is a
/// field a split of its former gave.
#[waits]
pub(crate) fn split<'w, 'b>(
    (cell, hole, goal): (Hole, HoleDescription, luminus_checker::Value),
    level: u32,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let unwritten = move || {
        fault(Wrong::Unwritten(
            "a split this proof by cases does not write",
        ))
    };
    let depth = checker.scope_depth(hole.scope);
    let written = checker.growing();
    let reader = Reader::of(checker, under).in_run(region().await);
    let types = reader.region.freeze(&checker.types_of(reader.context));
    let variable = written
        .variable(depth, depth - 1 - level)
        .map_err(|_| unwritten())?;
    let type_ = types[level as usize];
    let asked = checker.asked_at(hole.scope, variable);
    let former: Former = taken_former(asked, type_, checker).await?;
    if former.indexed || former.quotient || former.constructors == 0 {
        return Err(unwritten());
    }
    if split_before(world, hole.stands, (former.former, level)) {
        return Err(unwritten());
    }
    // The motive is the goal with the scrutinee as its one name: the
    // variable written as the binder after the scope, its own place left
    // out.
    let store = reader.store();
    let values = reader.region.freeze(
        &(0..=depth)
            .map(|at| store.variable(if at == depth { level } else { at }))
            .collect::<Vec<luminus_checker::Value>>(),
    );
    let left_out = reader
        .region
        .freeze(&(0..=depth).map(|at| at == level).collect::<Vec<bool>>());
    let writing = Unifying::writing(reader, world);
    let inversion = writing
        .invert((values, left_out), depth + 1, cell)
        .ok_or_else(unwritten)?;
    let Ok(motive) = writing
        .rename(goal, inversion.under(depth + 1))
        .await
        .map_err(fault)?
    else {
        return Err(unwritten());
    };
    let motive = written.branch(&[None], &[], motive);
    let mut branches: Array<(u32, luminus_terms::Branch)> = Array::new();
    for number in indices(0..former.constructors) {
        let branched: Branching = branching(asked, (type_, number), checker).await?;
        if !branched.fits {
            continue;
        }
        if !branched.equations.is_empty() {
            return Err(unwritten());
        }
        let scope = checker.scope_under(hole.scope, branched.context);
        let stands = Stands::Case {
            of: world.stands.intern(hole.stands),
            former: former.former,
            number,
            fields: depth,
        };
        let case = made(acting, stands, (scope, TypeOfHole::Made), world).await?;
        let inside = depth + branched.fields;
        let renaming: Vec<u32> = (0..inside).rev().collect();
        let body = written
            .unknown(inside, case, &renaming)
            .map_err(|_| unwritten())?;
        let names = vec![None; branched.fields as usize];
        branches = branches.with((number, written.branch(&names, &[], body)), world);
    }
    let term: Term = written.match_(variable, motive, branches.read(world), None, None);
    ask(checker.check(checker.asked_at(hole.scope, term).expecting(Some(goal)))).await?;
    tell(
        acting,
        cell,
        checker.solved(SolutionNode::Scoped(term, hole.scope)),
    )
    .await;
    Ok(())
}

/// Whether the variable at `level` is a field of a split of `former` that
/// the hole `stands` is a branch of, at any depth: such a field is not
/// split again at that former. O(the splits it comes from).
fn split_before(
    world: &Elaborating<'_>,
    stands: Stands,
    (former, level): (luminus_checker::Global, u32),
) -> bool {
    let mut stands = stands;
    loop {
        match stands {
            Stands::Case {
                of,
                former: split,
                fields,
                ..
            } => {
                if split == former && level >= fields {
                    return true;
                }
                stands = *world.stands.get(of);
            }
            Stands::TypeOf(of) | Stands::PrunedFrom(of) => stands = *world.stands.get(of),
            _ => return false,
        }
    }
}
