//! What is in scope where a hole stands: each variable, and the fields of
//! each at any depth, read as the searches read them. A read of the scope,
//! which the search for tokens and for facts (`features/tokens.rs`) and
//! the proofs (`features/proofs/`) each walk.
//!
//! Time: O(the variables and the fields met), each field's type a
//! question of the checker, and of tokens the class of each.

use luminus_checker::{
    Fielded, Global, Hold, Node, Reader, Standing, Value as CheckerValue, Wrong, fielded, held_at,
    value_at,
};
use luminus_rules::{Array, Refusal, ask, indices, region, waits};
use luminus_terms::{Class, Declaration, Term};

use crate::Elaborating;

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
