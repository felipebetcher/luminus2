//! The order of runs (`luminus_rules::OrderOfRuns`): where the run of an
//! action stands among the others, by what the action holds and never by
//! who posted it (`scratchpad/kernel-on-machine/design.md`, entry 5). It
//! orders which choice a barrier takes first, which stuck space it
//! refuses first, and which task a member run again in the order of the
//! source takes next. Each kind of action the core performs states it
//! here, and the listing takes no kind that does not.
//!
//! - **The place in the source first**: the node an action stands for or
//!   was made at, read off its node (`Elaborate`, an item of the table)
//!   or off the hole it decides (`Give`, a kind found, a default, a goal
//!   decided, a hypothesis taken), each hole by what its maker said it
//!   is; a pair to unify, or an equation, at the first in the source of
//!   the holes at its heads. An action that names no node (a member, the
//!   block's end, a pair of no hole) comes after every one that does.
//! - **Then the kind of action**, by where the language first lists it
//!   (`lib.rs`, `forms/mod.rs`).
//! - **Then what it holds**, each value by the order of solutions
//!   (`order.rs`): a hole by what its maker said it is, a term from its
//!   root, a solution by its kind first.
//!
//! A pair to unify is read by the holes at its heads, its member and its
//! comparison, not by its two values, which are values of the checker's
//! store and have no order of their own: two pairs alike in those are
//! equal here.
//!
//! Time: O(the terms the two hold, compared from their roots), each hole
//! O(how many holes it was made through).

use std::cmp::Ordering;

use luminus_checker::Unify;
use luminus_rules::{Cell, OrderOfRuns, Value as _, ValueId, ViewBinding};
use luminus_structures::Handle;
use luminus_terms::{Form, SourcePlace, Term};

use crate::Elaborating;
use crate::block::{ElaborateMember, EndBlock};
use crate::decided::Decide;
use crate::forms::entries::Defaulted;
use crate::forms::functions::FindKind;
use crate::forms::roles::DefaultTerm;
use crate::holes::{Elaborate, Give, Hole};
use crate::hypothesis::FromHypothesis;
use crate::order::{Ordered, holes, solutions, terms};
use crate::table::FromTable;
use crate::unify::{Equate, Taught, Through, Undecided};

/// The order of the runs of `$kind`: the place its run stands at, read
/// off `$run`, and two of its runs, `$first` and `$second`, by what they
/// hold, each read with `$ordered`.
macro_rules! runs_of {
    ($kind:ty, |$run:ident, $at:ident| $place:expr,
     |$first:pat_param, $second:pat_param, $ordered:ident| $order:expr) => {
        impl<'b> OrderOfRuns<Elaborating<'b>> for $kind {
            fn place(
                self,
                _: &[ViewBinding],
                world: &Elaborating<'b>,
                described: &dyn Fn(Cell) -> ValueId,
            ) -> Option<u64> {
                let ($run, $at) = (self, Ordered { world, described });
                $place.map(number)
            }
            fn order(
                (first, _): (Self, &[ViewBinding]),
                (second, _): (Self, &[ViewBinding]),
                world: &Elaborating<'b>,
                described: &dyn Fn(Cell) -> ValueId,
            ) -> Ordering {
                let ($first, $second, $ordered) = (first, second, Ordered { world, described });
                $order
            }
        }
    };
}

/// A place in the source as a number in the order of the text.
fn number(place: SourcePlace) -> u64 {
    u64::from(place.statement) << 32 | u64::from(place.node)
}

/// The terms of two lists, the shorter first, then each pair in turn.
fn all_terms(a: &[Term], b: &[Term], ordered: Ordered<'_, '_>) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        a.iter()
            .zip(b)
            .map(|(x, y)| terms(*x, *y, ordered))
            .find(|order| order.is_ne())
            .unwrap_or(Ordering::Equal)
    })
}

runs_of!(
    ElaborateMember,
    |_run, _at| None::<SourcePlace>,
    |a, b, _o| a.member.index().cmp(&b.member.index())
);

runs_of!(
    Elaborate,
    |run, at| Some(at.world.elaborated_place(run)),
    |a, b, o| {
        let (x, _, xm) = *o.world.elaborations.get(a.written);
        let (y, _, ym) = *o.world.elaborations.get(b.written);
        xm.index().cmp(&ym.index()).then_with(|| holes(x, y, o))
    }
);

runs_of!(
    Give,
    |run, at| hole_place(at.world.givings.get(run.0).0, at),
    |a, b, o| {
        let (xb, xv, xg, xm) = *o.world.givings.get(a.0);
        let (yb, yv, yg, ym) = *o.world.givings.get(b.0);
        holes(xb, yb, o)
            .then_with(|| holes(xv, yv, o))
            .then((xg as u8).cmp(&(yg as u8)))
            .then(xm.index().cmp(&ym.index()))
    }
);

runs_of!(
    FindKind,
    |run, at| hole_place(at.world.kinds.get(run.0).2, at),
    |a, b, o| {
        let (_, xt, xh) = *o.world.kinds.get(a.0);
        let (_, yt, yh) = *o.world.kinds.get(b.0);
        holes(xh, yh, o).then_with(|| terms(xt, yt, o))
    }
);

runs_of!(
    FromTable,
    |run, at| {
        let (_, (statement, node, _), _) = at.world.table_items.get(run.0);
        Some(crate::holes::place_of(*statement, *node))
    },
    |a, b, o| {
        let (_, (xs, xn, _), xa) = o.world.table_items.get(a.0);
        let (_, (ys, yn, _), ya) = o.world.table_items.get(b.0);
        (xs, xn.word())
            .cmp(&(ys, yn.word()))
            .then_with(|| all_terms(xa, ya, o))
    }
);

runs_of!(
    Defaulted,
    |run, at| {
        let (_, _, arguments) = at.world.defaults.get(run.0);
        term_place(*arguments.last()?, at)
    },
    |a, b, o| all_terms(
        &o.world.defaults.get(a.0).2,
        &o.world.defaults.get(b.0).2,
        o
    )
);

runs_of!(
    DefaultTerm,
    |run, at| term_place(at.world.term_defaults.get(run.0).1, at),
    |a, b, o| {
        let (_, xt, xd) = *o.world.term_defaults.get(a.0);
        let (_, yt, yd) = *o.world.term_defaults.get(b.0);
        terms(xt, yt, o).then_with(|| terms(xd, yd, o))
    }
);

runs_of!(Decide, |run, at| hole_place(run.0, at), |a, b, o| holes(
    a.0, b.0, o
));

runs_of!(
    FromHypothesis,
    |run, at| hole_place(run.0, at),
    |a, b, o| holes(a.0, b.0, o)
);

runs_of!(
    Equate,
    |run, at| {
        let (first, second) = *at.world.equations.get(run.0);
        let hole = |side: luminus_checker::Solved| match at.world.world.solution(side) {
            luminus_checker::Solution::Hole(hole) => Some(hole),
            luminus_checker::Solution::Scoped(term, _) => {
                match at.world.world.growing().form(term) {
                    Form::Unknown { unknown, .. } => Some(unknown),
                    _ => None,
                }
            }
            luminus_checker::Solution::Kind(_) => None,
        };
        first_place([hole(first), hole(second)], at)
    },
    |a, b, o| {
        let (x1, x2) = *o.world.equations.get(a.0);
        let (y1, y2) = *o.world.equations.get(b.0);
        solutions(x1, y1, o).then_with(|| solutions(x2, y2, o))
    }
);

runs_of!(
    Unify,
    |run, at| first_place(crate::rename::heads_as_met(run, at.world), at),
    |a, b, o| pairs(a, b, o)
);

runs_of!(
    Undecided,
    |run, at| first_place(crate::rename::heads_as_met(run.0, at.world), at),
    |a, b, o| pairs(a.0, b.0, o)
);

runs_of!(
    Through,
    |run, at| first_place(
        crate::rename::heads_as_met(at.world.throughs.get(run.0).0, at.world),
        at
    ),
    |a, b, o| {
        let (x, y) = (o.world.throughs.get(a.0), o.world.throughs.get(b.0));
        pairs(x.0, y.0, o).then_with(|| holes(x.4, y.4, o))
    }
);

runs_of!(
    Taught,
    |run, at| first_place(crate::rename::heads_as_met(run.0, at.world), at),
    |a, b, o| pairs(a.0, b.0, o)
);

runs_of!(EndBlock, |_run, _at| None::<SourcePlace>, |a, b, o| o
    .world
    .ends
    .get(a.0)
    .2
    .cmp(&o.world.ends.get(b.0).2));

/// Of the nodes `holes` stand for or were made at, the first in the source.
fn first_place(holes: [Option<Cell>; 2], ordered: Ordered<'_, '_>) -> Option<SourcePlace> {
    holes
        .into_iter()
        .flatten()
        .filter_map(|hole| hole_place(hole, ordered))
        .min_by_key(|place| (place.statement, place.node))
}

/// The node a hole stands for or was made at, by what its maker said it is.
fn hole_place(hole: Cell, ordered: Ordered<'_, '_>) -> Option<SourcePlace> {
    let described = (ordered.described)(hole);
    let entry: Hole = *ordered.world.described.get(Handle::of(described));
    ordered.world.made_at(entry.stands).1
}

/// The node a term that is a hole stands for or was made at.
fn term_place(term: Term, ordered: Ordered<'_, '_>) -> Option<SourcePlace> {
    match ordered.world.world.growing().form(term) {
        Form::Unknown { unknown, .. } => hole_place(unknown, ordered),
        _ => None,
    }
}

/// Two pairs to unify: by the holes at their heads, their member and their
/// comparison.
fn pairs(one: Unify, other: Unify, ordered: Ordered<'_, '_>) -> Ordering {
    let checker = &ordered.world.world;
    let heads = |pair| crate::rename::heads_as_met(pair, ordered.world);
    let hole = |a: Option<Cell>, b: Option<Cell>| match (a, b) {
        (Some(a), Some(b)) => holes(a, b, ordered),
        (Some(_), None) => Ordering::Less,
        (None, Some(_)) => Ordering::Greater,
        (None, None) => Ordering::Equal,
    };
    let ([x1, x2], [y1, y2]) = (heads(one), heads(other));
    let comparison = |pair| checker.unify_comparison(pair) as u8;
    hole(x1, y1)
        .then_with(|| hole(x2, y2))
        .then(
            checker
                .unify_member(one)
                .index()
                .cmp(&checker.unify_member(other).index()),
        )
        .then(comparison(one).cmp(&comparison(other)))
}
