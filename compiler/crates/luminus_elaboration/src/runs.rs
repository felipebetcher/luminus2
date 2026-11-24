//! The order of runs (`Equation::order_of_runs`): where the run of an
//! action stands among the others, by what the action holds and never by
//! who posted it (`scratchpad/kernel-on-machine/design.md`, entry 5). It
//! orders which choice a barrier takes first, which stuck space it
//! refuses first, and which task a member run again in the order of the
//! source takes next.
//!
//! - **The place in the source first**: the node an action stands for or
//!   was made at, read off its node (`Elaborate`, an item of the table)
//!   or off the hole it decides (`Give`, a kind found, a default, a goal
//!   decided, a hypothesis taken), each
//!   hole by what its maker said it is; a pair to unify, or an equation,
//!   at the first in the source of the holes at its heads. An action that
//!   names no node (a member, the block's end, a pair of no hole) comes
//!   after every one that does.
//! - **Then the kind of action**, in the order of `Run`. Every action
//!   the core posts is a kind of `Run`: one it does not list would
//!   compare equal to every other unlisted one, and where it ran would
//!   follow the order of the steps, so outside the tests an action of no
//!   listed kind stops the run at its first comparison.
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

use std::any::TypeId;
use std::cmp::Ordering;

use luminus_checker::Unify;
use luminus_rules::{ActionOnView, Cell, Performed, Value as RuleValue};
use luminus_structures::Handle;
use luminus_terms::{Form, SourcePlace, Term};

use crate::block::{ElaborateMember, EndBlock};
use crate::decided::Decide;
use crate::forms::entries::Defaulted;
use crate::forms::functions::FindKind;
use crate::forms::roles::DefaultTerm;
use crate::holes::{Elaborate, Give, Hole};
use crate::hypothesis::FromHypothesis;
use crate::order::{Ordered, holes, solutions, terms};
use crate::table::FromTable;
use crate::unify::{Equate, Taught};

/// A run, by the kind of its action, in the order kinds are ranked.
#[derive(Clone, Copy)]
enum Run {
    Member(ElaborateMember),
    Elaborate(Elaborate),
    Give(Give),
    FindKind(FindKind),
    Table(FromTable),
    Defaulted(Defaulted),
    DefaultTerm(DefaultTerm),
    Equate(Equate),
    Unify(Unify),
    Taught(Taught),
    End(EndBlock),
    Decide(Decide),
    Hypothesis(FromHypothesis),
    /// A test's action (`tests.rs`).
    Other,
}

impl Run {
    fn of(run: ActionOnView<'_>) -> Run {
        let (kind, value) = (run.action.question, run.action.value);
        let is = |listed: TypeId| kind == listed;
        if is(TypeId::of::<Performed<ElaborateMember>>()) {
            Run::Member(ElaborateMember::of(value))
        } else if is(TypeId::of::<Performed<Elaborate>>()) {
            Run::Elaborate(Elaborate::of(value))
        } else if is(TypeId::of::<Performed<Give>>()) {
            Run::Give(Give::of(value))
        } else if is(TypeId::of::<Performed<FindKind>>()) {
            Run::FindKind(FindKind::of(value))
        } else if is(TypeId::of::<Performed<FromTable>>()) {
            Run::Table(FromTable::of(value))
        } else if is(TypeId::of::<Performed<Defaulted>>()) {
            Run::Defaulted(Defaulted::of(value))
        } else if is(TypeId::of::<Performed<DefaultTerm>>()) {
            Run::DefaultTerm(DefaultTerm::of(value))
        } else if is(TypeId::of::<Performed<Decide>>()) {
            Run::Decide(Decide::of(value))
        } else if is(TypeId::of::<Performed<FromHypothesis>>()) {
            Run::Hypothesis(FromHypothesis::of(value))
        } else if is(TypeId::of::<Performed<Equate>>()) {
            Run::Equate(Equate::of(value))
        } else if is(TypeId::of::<Performed<Unify>>()) {
            Run::Unify(Unify::of(value))
        } else if is(TypeId::of::<Performed<Taught>>()) {
            Run::Taught(Taught::of(value))
        } else if is(TypeId::of::<Performed<EndBlock>>()) {
            Run::End(EndBlock::of(value))
        } else if cfg!(test) {
            Run::Other
        } else {
            unreachable!(
                "every action the core posts is a kind of `Run`, ranked in the order of runs"
            )
        }
    }

    fn rank(self) -> u8 {
        match self {
            Run::Member(_) => 0,
            Run::Elaborate(_) => 1,
            Run::Give(_) => 2,
            Run::FindKind(_) => 3,
            Run::Table(_) => 4,
            Run::Defaulted(_) => 5,
            Run::DefaultTerm(_) => 6,
            Run::Equate(_) => 7,
            Run::Unify(_) => 8,
            Run::Taught(_) => 9,
            Run::End(_) => 10,
            Run::Decide(_) => 11,
            Run::Hypothesis(_) => 12,
            Run::Other => 13,
        }
    }
}

/// The order of two runs.
pub(crate) fn runs(
    first: ActionOnView<'_>,
    second: ActionOnView<'_>,
    ordered: Ordered<'_, '_>,
) -> Ordering {
    let (one, other) = (Run::of(first), Run::of(second));
    let at = |run| {
        source(run, ordered).map_or((u32::MAX, u32::MAX), |place| (place.statement, place.node))
    };
    at(one)
        .cmp(&at(other))
        .then(one.rank().cmp(&other.rank()))
        .then_with(|| held(one, other, ordered))
}

/// The node in the source a run stands for or was made at.
fn source(run: Run, ordered: Ordered<'_, '_>) -> Option<SourcePlace> {
    let world = ordered.world;
    match run {
        Run::Elaborate(action) => Some(world.elaborated_place(action)),
        Run::Give(action) => hole_place(world.givings.get(action.0).0, ordered),
        Run::FindKind(action) => hole_place(world.kinds.get(action.0).2, ordered),
        Run::Table(action) => {
            let (_, (statement, node, _), _) = world.table_items.get(action.0);
            Some(crate::holes::place_of(*statement, *node))
        }
        Run::Defaulted(action) => {
            let (_, _, arguments) = world.defaults.get(action.0);
            term_place(*arguments.last()?, ordered)
        }
        Run::DefaultTerm(action) => term_place(world.term_defaults.get(action.0).1, ordered),
        Run::Decide(Decide(hole)) | Run::Hypothesis(FromHypothesis(hole)) => {
            hole_place(hole, ordered)
        }
        Run::Unify(pair) | Run::Taught(Taught(pair)) => {
            first_place(crate::rename::heads_as_met(pair, world), ordered)
        }
        Run::Equate(action) => {
            let (first, second) = *world.equations.get(action.0);
            let hole = |side: luminus_checker::Solved| match world.world.solution(side) {
                luminus_checker::Solution::Hole(hole) => Some(hole),
                luminus_checker::Solution::Scoped(term, _) => {
                    match world.world.growing().form(term) {
                        Form::Unknown { unknown, .. } => Some(unknown),
                        _ => None,
                    }
                }
                luminus_checker::Solution::Kind(_) => None,
            };
            first_place([hole(first), hole(second)], ordered)
        }
        Run::Member(_) | Run::End(_) | Run::Other => None,
    }
}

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
    let described = (ordered.described)(hole)?;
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

/// Two runs of one kind, by what they hold.
fn held(one: Run, other: Run, ordered: Ordered<'_, '_>) -> Ordering {
    let world = ordered.world;
    let all_terms = |a: &[Term], b: &[Term]| {
        a.len().cmp(&b.len()).then_with(|| {
            a.iter()
                .zip(b)
                .map(|(x, y)| terms(*x, *y, ordered))
                .find(|order| order.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    };
    match (one, other) {
        (Run::Member(a), Run::Member(b)) => a.member.index().cmp(&b.member.index()),
        (Run::Elaborate(a), Run::Elaborate(b)) => {
            let (x, _, xm) = *world.elaborations.get(a.written);
            let (y, _, ym) = *world.elaborations.get(b.written);
            xm.index()
                .cmp(&ym.index())
                .then_with(|| holes(x, y, ordered))
        }
        (Run::Give(a), Run::Give(b)) => {
            let (xb, xv, xg, xm) = *world.givings.get(a.0);
            let (yb, yv, yg, ym) = *world.givings.get(b.0);
            holes(xb, yb, ordered)
                .then_with(|| holes(xv, yv, ordered))
                .then((xg as u8).cmp(&(yg as u8)))
                .then(xm.index().cmp(&ym.index()))
        }
        (Run::FindKind(a), Run::FindKind(b)) => {
            let (_, xt, xh) = *world.kinds.get(a.0);
            let (_, yt, yh) = *world.kinds.get(b.0);
            holes(xh, yh, ordered).then_with(|| terms(xt, yt, ordered))
        }
        (Run::Table(a), Run::Table(b)) => {
            let (_, (xs, xn, _), xa) = world.table_items.get(a.0);
            let (_, (ys, yn, _), ya) = world.table_items.get(b.0);
            (xs, xn.word())
                .cmp(&(ys, yn.word()))
                .then_with(|| all_terms(xa, ya))
        }
        (Run::Defaulted(a), Run::Defaulted(b)) => {
            all_terms(&world.defaults.get(a.0).2, &world.defaults.get(b.0).2)
        }
        (Run::DefaultTerm(a), Run::DefaultTerm(b)) => {
            let (_, xt, xd) = *world.term_defaults.get(a.0);
            let (_, yt, yd) = *world.term_defaults.get(b.0);
            terms(xt, yt, ordered).then_with(|| terms(xd, yd, ordered))
        }
        (Run::Decide(Decide(a)), Run::Decide(Decide(b)))
        | (Run::Hypothesis(FromHypothesis(a)), Run::Hypothesis(FromHypothesis(b))) => {
            holes(a, b, ordered)
        }
        (Run::Equate(a), Run::Equate(b)) => {
            let (x1, x2) = *world.equations.get(a.0);
            let (y1, y2) = *world.equations.get(b.0);
            solutions(x1, y1, ordered).then_with(|| solutions(x2, y2, ordered))
        }
        (Run::Unify(a), Run::Unify(b)) | (Run::Taught(Taught(a)), Run::Taught(Taught(b))) => {
            pairs(a, b, ordered)
        }
        (Run::End(a), Run::End(b)) => world.ends.get(a.0).2.cmp(&world.ends.get(b.0).2),
        _ => Ordering::Equal,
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
