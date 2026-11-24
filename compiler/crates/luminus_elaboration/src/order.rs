//! The order of solutions by what they hold (`Equation::order`), which
//! a hole told two solutions that convert is settled at the least of
//! (`scratchpad/kernel-on-machine/design.md`, Instants, decision 2).
//!
//! It is total, and the same in every order of the steps: it reads
//! nothing numbered by that order.
//! - **Two solutions**: a kind, then a term, then another hole.
//! - **Two terms** are read together from the root: a node's tag, a
//!   hole's last, then what it holds of its own, then how many parts it
//!   has and each part, the first first; the first difference decides.
//!   What a node holds of its own is a variable's level, the member a
//!   mention names and, of two blocks, the blocks by their content
//!   (`Block::content_order`), a sort's class, a number, a field, a kind,
//!   an unknown's renaming, and the site of a sort or of a mention.
//! - **A hole** is read by what its maker said it is (`Hole`): the place
//!   in the source it stands at or was made at, then what it stands for
//!   there, through each hole it was pruned from or is the type of; then
//!   where it is read, by how many variables its scope binds and the
//!   member whose question made it, then the rest of its scope by what it
//!   holds (`World::scope_order`), then its type hole and the hole of
//!   what it gives, each read so.
//! - **A site** is read by where it was made (`SiteMade`), not by its
//!   number: at a place in the source, by a hole told at levels of its
//!   own, or as the path of a site of another block under one of the
//!   store, each with the member its mention names.
//!
//! Two solutions it finds equal hold the same terms, but for holes whose
//! makers said the same of them, or members of two blocks of the same
//! content: two such holes stand for one node in one place, so they are
//! one once either is decided, and where neither is the definition is
//! stuck at that node whichever is written.
//!
//! Time: O(the nodes the two terms share above their first difference),
//! each hole and site met O(how many holes it was made through).

use luminus_checker::{Solution, Solved};
use luminus_rules::{Cell, Value as RuleValue, ValueId};
use luminus_structures::Handle;
use luminus_terms::{Form, Import, Kind, Kinded, Site, SiteMade, Tag, Target, Term};
use std::cmp::Ordering;

use crate::Elaborating;
use crate::holes::{Hole, KindOf, Left, Reading, Stands};

/// What the order reads: the world, and what the maker of each hole said
/// it is, where the space sees it made.
#[derive(Clone, Copy)]
pub(crate) struct Ordered<'a, 'b> {
    pub(crate) world: &'a Elaborating<'b>,
    pub(crate) described: &'a dyn Fn(Cell) -> ValueId,
}

/// The order of two solutions by what they hold.
pub(crate) fn solutions(first: Solved, second: Solved, ordered: Ordered<'_, '_>) -> Ordering {
    let checker = &ordered.world.world;
    let rank = |solution: &Solution| match solution {
        Solution::Kind(_) => 0,
        Solution::Scoped(..) => 1,
        Solution::Hole(_) => 2,
    };
    match (checker.solution(first), checker.solution(second)) {
        (Solution::Kind(one), Solution::Kind(other)) => kind_rank(one).cmp(&kind_rank(other)),
        (Solution::Scoped(one, _), Solution::Scoped(other, _)) => terms(one, other, ordered),
        (Solution::Hole(one), Solution::Hole(other)) => holes(one, other, ordered),
        (one, other) => rank(&one).cmp(&rank(&other)),
    }
}

fn kind_rank(kind: Kind) -> u8 {
    match kind {
        Kind::Runs => 0,
        Kind::Erased => 1,
        Kind::Tracked => 2,
        Kind::Checked => 3,
    }
}

pub(crate) fn terms(first: Term, second: Term, ordered: Ordered<'_, '_>) -> Ordering {
    let written = ordered.world.world.growing();
    let mut pending = vec![(first, second)];
    while let Some((one, other)) = pending.pop() {
        luminus_structures::prototype::walk();
        if one == other {
            continue;
        }
        // A hole holds nothing of its own: a term that is one comes after
        // every term that holds something, so a hole is settled at a value
        // of its own where it has one.
        let rank = |term: Term| match written.tag(term) {
            Tag::Unknown => u8::MAX,
            tag => tag as u8,
        };
        let by_tag = rank(one).cmp(&rank(other));
        if by_tag != Ordering::Equal {
            return by_tag;
        }
        let (one, other) = (written.form(one), written.form(other));
        let own = match (one, other) {
            (Form::Variable(a), Form::Variable(b)) => a.cmp(&b),
            (Form::Mention(a, at), Form::Mention(b, bt)) => {
                targets(a, b, ordered).then_with(|| sites(at, bt, ordered))
            }
            (Form::Sort(a, at), Form::Sort(b, bt)) => {
                a.cmp(&b).then_with(|| sites(at, bt, ordered))
            }
            (
                Form::Number {
                    negative: a,
                    magnitude: x,
                    ..
                },
                Form::Number {
                    negative: b,
                    magnitude: y,
                    ..
                },
            ) => (a, x).cmp(&(b, y)),
            (Form::Offset { by: a, .. }, Form::Offset { by: b, .. }) => a.cmp(b),
            (Form::Projection { field: a, .. }, Form::Projection { field: b, .. })
            | (Form::Field { field: a, .. }, Form::Field { field: b, .. }) => a.cmp(&b),
            (Form::FunctionType { kind: a, .. }, Form::FunctionType { kind: b, .. })
            | (Form::Function { kind: a, .. }, Form::Function { kind: b, .. }) => match (a, b) {
                (Kinded::Is(a), Kinded::Is(b)) => kind_rank(a).cmp(&kind_rank(b)),
                (Kinded::Is(_), Kinded::Waits(_)) => Ordering::Less,
                (Kinded::Waits(_), Kinded::Is(_)) => Ordering::Greater,
                (Kinded::Waits(a), Kinded::Waits(b)) => kind_sites(a, b, ordered),
            },
            (
                Form::Unknown {
                    unknown: a,
                    renaming: x,
                },
                Form::Unknown {
                    unknown: b,
                    renaming: y,
                },
            ) => holes(a, b, ordered).then_with(|| x.iter().cmp(y.iter())),
            _ => Ordering::Equal,
        };
        if own != Ordering::Equal {
            return own;
        }
        let parts = |form: Form<'_, Cell>| {
            let mut parts = Vec::new();
            form.parts(|branch| written.branch_form(branch), &mut |part, _| {
                parts.push(part)
            });
            parts
        };
        let (ones, others) = (parts(one), parts(other));
        if ones.len() != others.len() {
            return ones.len().cmp(&others.len());
        }
        pending.extend(ones.into_iter().zip(others).rev());
    }
    Ordering::Equal
}

/// Two members mentioned: of the block first, then of other blocks by
/// their place in their block, and of two blocks by their content.
fn targets(first: Target, second: Target, ordered: Ordered<'_, '_>) -> Ordering {
    let written = ordered.world.world.growing();
    let member = |target: Target| match target {
        Target::Own(member) => (0, member.index()),
        Target::Imported(import) => (1, written.imported(import).1.index()),
    };
    member(first)
        .cmp(&member(second))
        .then_with(|| match (first, second) {
            (Target::Imported(a), Target::Imported(b)) => imports(Some(a), Some(b), ordered),
            _ => Ordering::Equal,
        })
}

/// Two imports, none first: by the member each names, then its block's
/// content.
fn imports(first: Option<Import>, second: Option<Import>, ordered: Ordered<'_, '_>) -> Ordering {
    let written = ordered.world.world.growing();
    match (first, second) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(a), Some(b)) => {
            let ((one, x), (other, y)) = (written.imported(a), written.imported(b));
            x.index()
                .cmp(&y.index())
                .then_with(|| luminus_terms::Block::content_order(one, other))
        }
    }
}

/// Two sites of the store, none first, by where each was made. Two paths
/// are ordered by their parents, then by their inner sites: a loop down
/// the parents, as deep as the instances they stand under.
fn sites(first: Option<Site>, second: Option<Site>, ordered: Ordered<'_, '_>) -> Ordering {
    let written = ordered.world.world.growing();
    let (mut first, mut second) = match (first, second) {
        (None, None) => return Ordering::Equal,
        (None, Some(_)) => return Ordering::Less,
        (Some(_), None) => return Ordering::Greater,
        (Some(a), Some(b)) => (a, b),
    };
    let rank = |made: &SiteMade<Cell>| match made {
        SiteMade::Written(..) => 0,
        SiteMade::Told(..) => 1,
        SiteMade::Path(..) => 2,
    };
    // The inner sites of the paths gone down, outermost first: each is
    // another block's, numbered in that block, and decides only where the
    // parents below it are one.
    let mut inner = Vec::new();
    let parents = loop {
        luminus_structures::prototype::walk();
        if first == second {
            break Ordering::Equal;
        }
        break match (written.site_made(first), written.site_made(second)) {
            (SiteMade::Written(a, x), SiteMade::Written(b, y)) => (a.statement, a.node)
                .cmp(&(b.statement, b.node))
                .then_with(|| imports(x, y, ordered)),
            (SiteMade::Told(a, x), SiteMade::Told(b, y)) => {
                holes(a, b, ordered).then_with(|| imports(x, y, ordered))
            }
            (SiteMade::Path(a, x), SiteMade::Path(b, y)) => {
                inner.push(x.cmp(&y));
                (first, second) = (a, b);
                continue;
            }
            (one, other) => rank(&one).cmp(&rank(&other)),
        };
    };
    inner
        .into_iter()
        .rev()
        .fold(parents, |order, inner| order.then(inner))
}

/// Two kinds nobody wrote, each a site of the block (a name, not a hole),
/// by the node each was written at.
fn kind_sites(first: Cell, second: Cell, ordered: Ordered<'_, '_>) -> Ordering {
    let place = |site: Cell| {
        ordered
            .world
            .world
            .kind_sites
            .get(&site)
            .map(|(_, _, place)| (place.statement, place.node))
    };
    place(first).cmp(&place(second))
}

/// Two holes, by what their makers said they are.
pub(crate) fn holes(first: Cell, second: Cell, ordered: Ordered<'_, '_>) -> Ordering {
    let checker = &ordered.world.world;
    let entry = |hole: Cell| {
        *ordered
            .world
            .described
            .get(Handle::of((ordered.described)(hole)))
    };
    let stands = |hole: Hole| {
        let (mut key, mut cells) = (Vec::new(), Vec::new());
        stands_key(hole.stands, ordered.world, &mut key, &mut cells);
        (key, cells)
    };
    let scope = |hole: Hole| {
        (
            checker.scope_depth(hole.scope),
            checker.scope_member(hole.scope).index(),
        )
    };
    // Each pair of holes to read, the next last: a pair of two holes, or
    // the order of a hole against none.
    let mut pending: Vec<Result<(Cell, Cell), Ordering>> = vec![Ok((first, second))];
    while let Some(next) = pending.pop() {
        let (one, other) = match next {
            Ok(pair) => pair,
            Err(Ordering::Equal) => continue,
            Err(order) => return order,
        };
        luminus_structures::prototype::walk();
        if one == other {
            continue;
        }
        let (one, other) = (entry(one), entry(other));
        let ((one_key, one_cells), (other_key, other_cells)) = (stands(one), stands(other));
        let order = one_key
            .cmp(&other_key)
            .then_with(|| scope(one).cmp(&scope(other)))
            .then_with(|| checker.scope_order(one.scope, other.scope));
        if order.is_ne() {
            return order;
        }
        for (a, b) in [(one.gives, other.gives), (one.type_, other.type_)] {
            pending.push(match (a, b) {
                (Some(a), Some(b)) => Ok((a, b)),
                (a, b) => Err(a.is_some().cmp(&b.is_some())),
            });
        }
        // Equal keys walk the same layers, so name as many holes.
        pending.extend(one_cells.into_iter().zip(other_cells).rev().map(Ok));
    }
    Ordering::Equal
}

/// What a hole stands for as words in the order of the source: the place
/// it stands at or was made at, then each layer it was made through, out
/// to the node, statement or call; and the holes it names on the way, in
/// `cells`, which the order reads after the words.
fn stands_key(stands: Stands, world: &Elaborating<'_>, key: &mut Vec<u32>, cells: &mut Vec<Cell>) {
    let place = world.made_at(stands).1;
    key.extend(place.map_or([u32::MAX, u32::MAX], |place| [place.statement, place.node]));
    let mut stands = stands;
    loop {
        stands = match stands {
            Stands::Node {
                statement,
                node,
                reading,
                ..
            } => {
                key.extend([0, statement, node.word()]);
                match reading {
                    Reading::Value => key.push(0),
                    Reading::Result(first) => key.extend([7, first]),
                    Reading::NoValue => key.push(8),
                    Reading::Signature => key.push(1),
                    Reading::Inferred => key.push(2),
                    Reading::Subject => key.push(3),
                    Reading::Rest(at) => key.extend([4, at]),
                    Reading::Patterned(patterns) => {
                        let patterns = world.patterned.get(patterns);
                        key.extend([5, patterns.len() as u32]);
                        for &(level, node) in patterns.iter() {
                            key.extend([level, node.word()]);
                        }
                    }
                    // An end of a loop, by the loop's node.
                    Reading::End(looping) => {
                        key.extend([6, world.loopings.get(looping).node.word()]);
                    }
                }
                return;
            }
            Stands::LeftOut {
                statement,
                node,
                left,
            } => {
                let left = match left {
                    Left::Binder { index, within } => {
                        cells.push(within);
                        [0, index]
                    }
                    Left::Hole => [1, 0],
                    Left::NoValue => [3, 0],
                    Left::Key { index, within } => {
                        cells.push(within);
                        [2, index]
                    }
                };
                return key.extend([1, statement, node.word(), left[0], left[1]]);
            }
            Stands::Kind {
                statement,
                node,
                of,
            } => {
                let of = match of {
                    KindOf::FunctionType => 0,
                    KindOf::Function => 1,
                };
                return key.extend([2, statement, node.word(), of]);
            }
            Stands::Binding {
                statement,
                node,
                mark,
            } => {
                let mark = mark.map_or(0, |class| 1 + class as u32);
                return key.extend([3, statement, node.word(), mark]);
            }
            Stands::PrunedFrom(of) => {
                key.push(4);
                *world.stands.get(of)
            }
            Stands::Case { of, number, .. } => {
                key.extend([7, number]);
                *world.stands.get(of)
            }
            Stands::TypeOf(of) => {
                key.push(5);
                *world.stands.get(of)
            }
            Stands::Unwritten { of, place, .. } => {
                key.extend([6, place.statement, place.node]);
                *world.stands.get(of)
            }
        };
    }
}
