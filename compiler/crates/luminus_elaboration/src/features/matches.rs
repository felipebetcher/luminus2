//! A `match` (`language/syntax.md`, `match`): the decision tree of its
//! branches (`patterns.rs`), over a subject that is a hole for its
//! scrutinee's node, read with no type expected.
//!
//! Time: a hole for the subject, then the tree's.

use luminus_checker::Wrong;
use luminus_rules::{Acting, Array, Feature, Refusal, Rules, Within, waits};
use luminus_syntax::Expression;

use crate::Elaborating;
use crate::features::{at, node_kinds, part, written};
use crate::holes::{Elaborate, Reading, TypeOfHole};

pub struct Matches;
impl Feature for Matches {}

node_kinds!(Matches: MatchForm, MatchEndForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Matches, R>,
) -> Within<'w, Elaborating<'b>, Matches, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<MatchForm, _, _, _>(match_form)
        .perform_for::<MatchEndForm, _, _, _>(match_form)
}

#[waits]
pub(crate) fn match_form<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Match {
        scrutinee,
        branches,
    } = at.statement.expression(at.node)
    else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let rows = {
        let mut rows = Array::new();
        for branch in branches {
            let Some(branch) = at.statement.branch(branch) else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            rows = rows.with((branch.pattern, branch.body), world);
        }
        rows
    };
    // The subject is read with no type expected: its type is found from
    // it.
    let (_, subject) = part(
        (at, acting),
        (scrutinee, Reading::Subject),
        (at.scope, at.locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let subject = (subject, scrutinee);
    let term = crate::features::patterns::tree((at, acting), subject, rows, world).await?;
    written(at, term, acting, world).await
}
