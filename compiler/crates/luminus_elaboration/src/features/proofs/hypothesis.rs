//! A hypothesis in scope (`language/syntax.md`, A proposition left out):
//! the sixth of the language's ways of finding what the source leaves
//! out, after tokens, a type's one value, decided holes, the table of
//! instances and a fact in scope.
//!
//! - **An item for each hole asked for at a type**, posted beside its
//!   decided hole (`holes.rs`): an action of the sixth stage, whose trials
//!   hold to the end of their frame (`Action::holds_to_end`).
//! - **It reads, and waits.** It reads the hole's type with the checker's
//!   reader, which waits on a hole at its head. A type that is no
//!   proposition is none of this stage's: data is never searched.
//! - **It chooses.** A hypothesis is a variable of the hole's scope or a
//!   field of one, of a record or a tuple at any depth, whose type is a
//!   proposition. They are tried the innermost variable first, and the
//!   fields of one in the order of their paths, each record met once on
//!   the way down, so a record that holds itself ends. Each is a trial: the
//!   checker checks the variable at the hole's type, which unifies the
//!   holes the type holds with the hypothesis's, and the hole is told the
//!   variable. A candidate whose type does not fit is given up at once;
//!   one taken is given up where a later choice of the definition is then
//!   left with no answer, and the next is tried. Where the hole was
//!   decided otherwise, two proofs of one proposition convert, and the
//!   first candidate that fits is kept with no change.
//! - **What the checker checks** is the hypothesis written in: the rule of
//!   a variable or a projection, at the hole's type.
//!
//! Time: for each variable and field met, the reading of its type, and
//! for each candidate tried, the check of one term.

use luminus_checker::{
    Fielded, Global, Hold, Node, Reader, Scope, SolutionNode, Standing, Value as CheckerValue,
    Wrong, fielded, held_at, value_at,
};
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Hole, Refusal, Stage, ask, attempt,
    indices, region, tell, waits,
};
use luminus_terms::{Class, Declaration, Term};

use crate::Elaborating;
use crate::features::proofs::decided::mention;
use crate::holes::entry;

/// The stage of a hypothesis: the sixth of the language's ways of finding
/// what the source leaves out.
pub(crate) const HYPOTHESIS: Stage = Stage(6);

/// That a hole the source leaves out takes a hypothesis in scope where its
/// type is a proposition: an action of the sixth stage, posted by the
/// question that asks for it at a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct FromHypothesis(pub(crate) Hole);

impl Action for FromHypothesis {
    type Owner = super::Proofs;
}

impl<'b> Choice<Elaborating<'b>> for FromHypothesis {
    const STAGE: Stage = HYPOTHESIS;
    fn hole(self, _: &Elaborating<'b>) -> Option<Hole> {
        Some(self.0)
    }
    /// A candidate is given up where a later proposition of the
    /// definition is then left with no answer.
    const HOLDS_TO_END: bool = true;
}

/// The hole of `action` told the innermost hypothesis in scope that fits
/// its type, each candidate in a trial.
#[waits]
pub(crate) fn from_hypothesis<'w, 'b>(
    action: FromHypothesis,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let cell = action.0;
    let hole = entry(cell, world).await;
    let Some(type_) = hole.type_ else {
        return Ok(());
    };
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let depth = checker.scope_depth(hole.scope);
    let type_term = mention(world, type_, depth).map_err(|()| fault(Wrong::Malformed))?;
    let goal = value_at(checker.asked_at(hole.scope, type_term), type_term, checker).await?;
    let reader = Reader::of(checker, under).in_run(region().await);
    if !reader.is_proposition(goal).await.map_err(fault)? {
        return Ok(());
    }
    let candidates = in_scope(world, hole).await?;
    for at in indices(0..candidates.len()) {
        let (term, _) = candidates.read(world)[at];
        let tried = attempt(acting, taken((cell, hole.scope, goal), term, acting, world)).await;
        if tried.is_ok() {
            return Ok(());
        }
    }
    Ok(())
}

/// The hypotheses in scope where `hole` stands, each written there with
/// its type: of what is met in scope (`met_in_scope`), what is of a
/// proposition. O(what is met), each a reading of its type.
#[waits]
pub(crate) fn in_scope<'w, 'b>(
    world: &'w Elaborating<'b>,
    hole: crate::holes::HoleDescription,
) -> Result<Array<(Term, CheckerValue)>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let reader = Reader::of(checker, under).in_run(region().await);
    let met = met_in_scope(world, (hole, Met::Everything)).await?;
    let mut found: Array<(Term, CheckerValue)> = Array::new();
    for at in indices(0..met.len()) {
        let (term, type_, _) = met.read(world)[at];
        if reader.is_proposition(type_).await.map_err(fault)? {
            found = found.with((term, type_), world);
        }
    }
    Ok(found)
}

/// What a walk of what is in scope meets: everything, the hypotheses
/// read off it; the tokens (`tokens.rs`), where a value held otherwise
/// than `tracked` or `linear` is not looked into, since a class is at
/// least each of its fields', and only one held `tracked` is kept; or the
/// facts, where a value held `ghost` is kept and a proof is not looked
/// into. So the searches read no field of a proof, whose type may wait on
/// what a later stage finds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Met {
    Everything,
    Tokens,
    Facts,
}

/// What is met in scope where `hole` stands, each written there with its
/// type and the level of the variable it is of: each variable of the
/// scope, then its fields at any depth, each a record or a tuple, the
/// innermost variable first and the fields of one in the order of their
/// paths, each record met once on a path, as `met` says. A record is a
/// `type` of one constructor and no index, whose fields a projection
/// reads; any other `type` is no record, whatever constructor a value of
/// it is. O(the variables and the fields met), each field's type a
/// question of the checker, and of tokens the class of each.
#[waits]
pub(crate) fn met_in_scope<'w, 'b>(
    world: &'w Elaborating<'b>,
    (hole, met): (crate::holes::HoleDescription, Met),
) -> Result<Array<(Term, CheckerValue, u32)>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let depth = checker.scope_depth(hole.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let types = reader.region.freeze(&checker.types_of(reader.context));
    let mut found: Array<(Term, CheckerValue, u32)> = Array::new();
    for at in indices(0..depth as usize) {
        let place = depth - 1 - at as u32;
        // A variable marked `ghost` gives no token; it may be a fact.
        if met == Met::Tokens && checker.scope_mark(hole.scope, place) == Some(Class::Ghost) {
            continue;
        }
        let variable = checker
            .growing()
            .variable(depth, depth - 1 - place)
            .map_err(|_| fault(Wrong::Malformed))?;
        let mut pending: Array<(Term, Array<Global>)> =
            Array::of([(variable, Array::new())], world);
        while let Some(&(term, path)) = pending.read(world).last() {
            pending = Array::of(
                pending.read(world)[..pending.len() - 1].iter().copied(),
                world,
            );
            // A variable's type is the scope's; a field's, the checker's of
            // its projection.
            let type_ = match term == variable {
                true => types[place as usize],
                false => {
                    let asked = checker.asked_at(hole.scope, term);
                    checker.type_found(ask(checker.infer(asked)).await?)
                }
            };
            let kept = match met {
                Met::Everything => true,
                Met::Tokens => {
                    let at = checker.asked_at(hole.scope, term);
                    match held_at(at, (type_, Standing::Runs), checker).await? {
                        Hold::Tracked => true,
                        Hold::Linear => false,
                        Hold::Free | Hold::Ghost => continue,
                    }
                }
                Met::Facts => {
                    let at = checker.asked_at(hole.scope, term);
                    let ghost = checker.scope_mark(hole.scope, place) == Some(Class::Ghost)
                        || held_at(at, (type_, Standing::Runs), checker).await? == Hold::Ghost;
                    if ghost && reader.is_proposition(type_).await.map_err(fault)? {
                        continue;
                    }
                    ghost
                }
            };
            if kept {
                found = found.with((term, type_, place), world);
            }
            // A record is a `type` of one constructor and no index, met once
            // on a path; which fields it has is the checker's (`fielded`).
            let head = reader.weak_head(type_).await.map_err(fault)?;
            let former = match reader.store().node(head) {
                Node::Rigid {
                    global, arguments, ..
                } => {
                    let &[_] = checker.source(global.source).constructors(global.member) else {
                        continue;
                    };
                    let declared = reader.declaration(global).await.map_err(fault)?;
                    let Some((Declaration::Former { parameters, .. }, _)) = declared else {
                        continue;
                    };
                    if reader.store().list(arguments).len() != parameters as usize
                        || path.read(world).contains(&global)
                    {
                        continue;
                    }
                    Some(global)
                }
                Node::TupleType(_) => None,
                _ => continue,
            };
            let asked = checker.asked_at(hole.scope, term);
            let value = value_at(asked, term, checker).await?;
            let Fielded::Fields(fields) = fielded(asked, (value, type_), checker).await? else {
                continue;
            };
            let count = fields.names(checker).count();
            let path = match former {
                Some(former) => path.with(former, world),
                None => path,
            };
            // The first field is taken first.
            for field in (0..count).rev() {
                let projected = checker.growing().projection(term, field as u32);
                pending = pending.with((projected, path), world);
            }
        }
    }
    Ok(found)
}

/// The hole `cell`, at `scope` and of the type `goal`, told `term`, a
/// hypothesis there, which the checker checks at that type: a proof of
/// `goal`, a proposition, so no rule reads it by its head
/// (`SolutionNode::Whole`).
#[waits]
fn taken<'w, 'b>(
    (cell, scope, goal): (Hole, Scope, CheckerValue),
    term: Term,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    ask(checker.check(checker.asked_at(scope, term).expecting(Some(goal)))).await?;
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
