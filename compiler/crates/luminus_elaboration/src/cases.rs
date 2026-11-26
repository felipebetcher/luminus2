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
//! - **A value that is no variable** (`split_value`), a call a `match`
//!   waits on, is taken over by a new variable: the `match` on it whose
//!   motive is the function of the hypotheses in scope that read it to the
//!   goal, each with the value written as the motive's variable
//!   (`Unifying::taking_over`), applied to those hypotheses. So in each
//!   branch they read the constructor where they read the value, and
//!   compute: `Equal(flip(pick(n)), pick(n))` is `Equal(flip(.Red), .Red)`
//!   where `pick(n)` is `.Red`. The value is a call of a member given all
//!   its arguments, whose type the member's gives.
//! - **Not written yet**: a field of a value as a scrutinee; a `type` with
//!   indices, whose branches state hypotheses; the bounds of an atom
//!   before the product of its cases.
//!
//! Time: for each constructor, its branching and a hole; the check of the
//! `match`; for a value taken over, the writing of the goal and of each
//! hypothesis in scope. Space: the term and a hole for each branch.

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
        if branched.hypotheses != 0 {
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

/// The hole `cell`, of the goal `goal`, told the `match` on `taken`, a
/// value that is no variable, at the motive that takes it over: the
/// function of the hypotheses in scope that read it to the goal, applied
/// to them; each branch a hole of its own. Refused where its type is not
/// read, or is no `type` this split reads.
#[waits]
pub(crate) fn split_value<'w, 'b>(
    (cell, hole, goal): (Hole, HoleDescription, luminus_checker::Value),
    taken: luminus_checker::Value,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let unwritten = move |at: u32| {
        if std::env::var_os("LUMINUS_DECIDED").is_some() {
            eprintln!("TRACE split_value unwritten {at}");
        }
        fault(Wrong::Unwritten(
            "a split this proof by cases does not write",
        ))
    };
    if std::env::var_os("LUMINUS_DECIDED").is_some() {
        eprintln!("TRACE split_value begins");
    }
    let depth = checker.scope_depth(hole.scope);
    let written = checker.growing();
    let reader = Reader::of(checker, under).in_run(region().await);
    let store = reader.store();
    let Some(type_) = crate::closure::called_type(reader, taken)
        .await
        .map_err(fault)?
    else {
        return Err(unwritten(1));
    };
    // The scope as it is, and a binder after it the value is written as.
    let values = reader.region.freeze(
        &(0..=depth)
            .map(|at| store.variable(at))
            .collect::<Vec<luminus_checker::Value>>(),
    );
    let left_out = reader
        .region
        .freeze(&(0..=depth).map(|_| false).collect::<Vec<bool>>());
    let writing = Unifying::writing(reader, world);
    let inversion = writing
        .invert((values, left_out), depth + 1, cell)
        .ok_or_else(|| unwritten(2))?;
    let inversion = writing.taking_over(inversion, (taken, depth));
    let at_scope = move |term: Result<Result<Term, _>, _>| match term {
        Ok(Ok(term)) => Ok(term),
        Ok(Err(_)) => Err(unwritten(3)),
        Err(wrong) => Err(fault(wrong)),
    };
    let renamed = writing.rename(taken, inversion.under(depth)).await;
    let scrutinee = at_scope(renamed)?;
    let asked = checker.asked_at(hole.scope, scrutinee);
    let former: Former = taken_former(asked, type_, checker).await?;
    if former.indexed || former.quotient || former.constructors == 0 {
        return Err(unwritten(4));
    }
    // A value is taken over only at a type of another former than the
    // splits around: a branch reads what the split took over at the
    // constructor, and the value as it stands again.
    if split_around(world, hole.stands, former.former) {
        return Err(unwritten(8));
    }
    // The hypotheses in scope that read the value, each written with it
    // as the motive's variable, under those before it.
    let in_scope = crate::hypothesis::in_scope(world, hole).await?;
    let mut read: Array<(Term, Term)> = Array::new();
    for at in indices(0..in_scope.len()) {
        let (proof, hypothesis) = in_scope.read(world)[at];
        let inside = depth + 1 + read.len() as u32;
        let renamed = writing.rename(hypothesis, inversion.under(inside)).await;
        let type_ = at_scope(renamed)?;
        let reads = written.free_range(type_) > 0
            && crate::decided::places_named(world, type_, inside).contains(&depth);
        if std::env::var_os("LUMINUS_DECIDED").is_some() {
            eprintln!(
                "TRACE split_value hypothesis {at} named {:?} inside {inside} depth {depth} taken {:?} hyp {:?}",
                crate::decided::places_named(world, type_, inside),
                taken,
                hypothesis
            );
        }
        if reads {
            read = read.with((proof, type_), world);
        }
    }
    let inside = depth + 1 + read.len() as u32;
    let renamed = writing.rename(goal, inversion.under(inside)).await;
    let result = at_scope(renamed)?;
    let motive = {
        let binders: Vec<luminus_terms::Binder> = read
            .read(world)
            .iter()
            .map(|&(_, type_)| luminus_terms::Binder {
                type_,
                name: None,
                mark: None,
                constant: false,
                default: luminus_terms::Default::Written,
            })
            .collect();
        match binders.is_empty() {
            true => result,
            false => written.function_type(luminus_terms::Kind::Erased, &binders, result),
        }
    };
    let motive = written.branch(&[None], &[], motive);
    let equal = crate::closure::Lemmas::of(world, hole)
        .ok_or_else(|| unwritten(7))?
        .equal;
    let mut branches: Array<(u32, luminus_terms::Branch)> = Array::new();
    for number in indices(0..former.constructors) {
        let branched: Branching = branching(asked, (type_, number), checker).await?;
        if !branched.fits {
            continue;
        }
        // The equation of the value with the constructor at its fields,
        // each hypothesis the branch states, the `Equal` of the sides the
        // checker's rule reads, written under the fields and the
        // hypotheses before it.
        let fields = depth + branched.fields;
        let sides = reader.region.freeze(store.list(branched.equations));
        let mut hypotheses: Array<Term> = Array::new();
        for at in indices(0..branched.hypotheses as usize) {
            let level = fields + at as u32;
            let values = reader.region.freeze(
                &(0..level)
                    .map(|at| store.variable(at))
                    .collect::<Vec<luminus_checker::Value>>(),
            );
            let none = reader
                .region
                .freeze(&(0..level).map(|_| false).collect::<Vec<bool>>());
            let inversion = writing
                .invert((values, none), level, cell)
                .ok_or_else(|| unwritten(5))?;
            let mut written_sides: Array<Term> = Array::new();
            for side in indices(0..3) {
                let renamed = writing
                    .rename(sides[3 * at + side], inversion.under(level))
                    .await;
                written_sides = written_sides.with(at_scope(renamed)?, world);
            }
            let equation = written.application(equal, written_sides.read(world));
            hypotheses = hypotheses.with(equation, world);
        }
        let scope = checker.scope_under(hole.scope, branched.context);
        let stands = Stands::Case {
            of: world.stands.intern(hole.stands),
            former: former.former,
            number,
            fields: depth,
        };
        let case = made(acting, stands, (scope, TypeOfHole::Made), world).await?;
        let inside = fields + branched.hypotheses;
        let renaming: Vec<u32> = (0..inside).rev().collect();
        let body = written
            .unknown(inside, case, &renaming)
            .map_err(|_| unwritten(6))?;
        let names = vec![None; (branched.fields + branched.hypotheses) as usize];
        let branch = written.branch(&names, hypotheses.read(world), body);
        branches = branches.with((number, branch), world);
    }
    let split = written.match_(scrutinee, motive, branches.read(world), None, None);
    if std::env::var_os("LUMINUS_DECIDED").is_some() {
        eprintln!(
            "TRACE split_value {} branches, {} hypotheses",
            branches.len(),
            read.len()
        );
    }
    let term: Term = match read.is_empty() {
        true => split,
        false => {
            let proofs: Vec<Term> = read.read(world).iter().map(|&(proof, _)| proof).collect();
            written.application(split, &proofs)
        }
    };
    let checked =
        ask(checker.check(checker.asked_at(hole.scope, term).expecting(Some(goal)))).await;
    if std::env::var_os("LUMINUS_DECIDED").is_some() {
        eprintln!("TRACE split_value checked {:?}", checked.is_ok());
    }
    checked?;
    tell(
        acting,
        cell,
        checker.solved(SolutionNode::Scoped(term, hole.scope)),
    )
    .await;
    Ok(())
}

/// Whether the hole `stands` is a branch of a split of `former`, at any
/// depth. O(the splits it comes from).
fn split_around(world: &Elaborating<'_>, stands: Stands, former: luminus_checker::Global) -> bool {
    let mut stands = stands;
    loop {
        match stands {
            Stands::Case {
                of, former: split, ..
            } => {
                if split == former {
                    return true;
                }
                stands = *world.stands.get(of);
            }
            Stands::TypeOf(of) | Stands::PrunedFrom(of) => stands = *world.stands.get(of),
            _ => return false,
        }
    }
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
