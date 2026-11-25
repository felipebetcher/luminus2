//! What a member's work met, said as a fault of the language
//! (`scratchpad/kernel-on-machine/design.md`, Faults).
//!
//! A member that fails is run again in an attempt opened in the order of
//! the source (`block.rs`). That attempt is refused with what it met
//! first, which the engine hands the world with the questions and actions
//! it was met under, innermost first (`Runs::failed`). So a member's fault
//! is read off its own work, and no rule has a field to fill:
//! - **its member** is the `ElaborateMember` it was met under, whatever
//!   member the rule that met it wrote, or none;
//! - **its place** is the node or token a rule placed it at while the
//!   hole lived; for two values the language's equation refused, the node
//!   of the hole the pair was met at that stands first; else the node of
//!   the innermost `Elaborate` it was met under;
//! - **a group no step could move** is LUS2002 for the hole its tasks
//!   waited on that stands first in the source (`language/syntax.md`,
//!   What is left out), at the node it stands for or was made at; so is a
//!   hole whose only solution would hold itself. On no hole, it is at the
//!   innermost node. What the source leaves out that nothing decides, a
//!   binder a call leaves out or a `_`, is counted apart: the stages after
//!   unification that would find it are not written (`forms/entries.rs`);
//! - **a failure no rule of the core can meet** (a fact's join refused, a
//!   required question that answers otherwise) is a fault of the
//!   elaborator, at the innermost node.
//!
//! Time: O(the questions and actions the failure was met under), and the
//! chain of what each hole waited on stands for.

use std::any::TypeId;

use luminus_checker::Wrong;
use luminus_rules::{Asked, Met, Performed, Refusal};
use luminus_terms::SourcePlace;

use crate::Elaborating;
use crate::block::ElaborateMember;
use crate::holes::{Elaborate, Left, Stands};

/// What the source leaves out that nothing decides is counted apart as:
/// the stages after unification that would find it are not written.
fn left_open(left: Left) -> &'static str {
    match left {
        Left::Binder { .. } | Left::Key { .. } => "a binder left out that unification leaves open",
        Left::Hole => "a `_` that unification leaves open",
        Left::NoValue => "a block with no value at a type of no one value",
    }
}

/// The refusal of a member's attempt in the order of the source that met
/// `met` under `under`, innermost first.
pub(crate) fn refusal_of(world: &Elaborating<'_>, met: Met<'_>, under: &[Asked]) -> Refusal {
    let checker = world.world();
    let member = under.iter().find_map(|asked| {
        (asked.question == TypeId::of::<Performed<ElaborateMember>>())
            .then(|| ElaborateMember::of(asked.value).member)
    });
    let node = under.iter().find_map(|asked| {
        (asked.question == TypeId::of::<Performed<Elaborate>>())
            .then(|| world.elaborated_place(Elaborate::of(asked.value)))
    });
    let Some(member) = member else {
        // Met in no member's work: what the try asks of the block's ends.
        return match met {
            Met::Refused(refusal) => refusal,
            _ => Refusal::Reason(Reason::Conflicted),
        };
    };
    let at = |place: Option<SourcePlace>, wrong| match place {
        Some(place) => checker.node_fault(member, place, wrong),
        None => checker.member_fault(member, wrong),
    };
    let refusal = match met {
        Met::Refused(refusal) => match node {
            Some(place) => checker.placed_at_node(refusal, place),
            None => refusal,
        },
        Met::Stuck(holes) => match first_in_source(world, holes) {
            Some(stands) => {
                let (stands, place) = world.made_at(stands);
                match stands {
                    Stands::LeftOut { left, .. } => {
                        at(place.or(node), Wrong::Unwritten(left_open(left)))
                    }
                    _ => at(place.or(node), Wrong::Undecided),
                }
            }
            None => at(node, Wrong::Undecided),
        },
        Met::Unequal(refusal, described) => {
            let made = world.made_at(world.described(described).stands).1;
            match made.or(node) {
                Some(place) => checker.placed_at_node(refusal, place),
                None => refusal,
            }
        }
        Met::Cycle(described) => {
            let stands = world.described(described).stands;
            at(world.made_at(stands).1.or(node), Wrong::Undecided)
        }
        Met::Unmet(_) | Met::Clash => at(node, Wrong::Malformed),
    };
    checker.of_member(refusal, member)
}

/// Of the holes `holes`, by what their makers said each is, what the one
/// that stands first in the source stands for: by the bytes of the node
/// each stands for or was made at, the first given where two are one. A
/// hole one rule alone decides (`decided_by_its_rule`) is passed over
/// where another is among them: its rule waits on what nothing decides,
/// and that is what the group lacks.
fn first_in_source(world: &Elaborating<'_>, holes: &[luminus_rules::ValueId]) -> Option<Stands> {
    let undecided: Vec<luminus_rules::ValueId> = holes
        .iter()
        .copied()
        .filter(|&hole| !world.described(hole).stands.decided_by_its_rule())
        .collect();
    let holes = match undecided.is_empty() {
        true => holes,
        false => &undecided[..],
    };
    let at = |stands: Stands| {
        let place = world.made_at(stands).1?;
        let statement = world.syntax().statements[place.statement as usize];
        let node = luminus_syntax::Node::from_word(place.node)?;
        Some((place.statement, statement.node_bytes(node).start))
    };
    let mut first: Option<(Stands, Option<(u32, u32)>)> = None;
    for &hole in holes {
        let stands = world.described(hole).stands;
        let place = at(stands);
        let earlier = match (&first, place) {
            (None, _) => true,
            (Some((_, None)), Some(_)) => true,
            (Some((_, Some(least))), Some(place)) => place < *least,
            (Some(_), None) => false,
        };
        if earlier {
            first = Some((stands, place));
        }
    }
    first.map(|(stands, _)| stands)
}

impl Elaborating<'_> {
    /// What `stands` comes to through each type hole and each prune, and
    /// the node it stands for or was made at: a binder left out at its
    /// call, a kind at its function. A loop down the chain.
    pub(crate) fn made_at(&self, stands: Stands) -> (Stands, Option<SourcePlace>) {
        let mut stands = stands;
        loop {
            stands = match stands {
                Stands::Node {
                    statement, node, ..
                } => return (stands, Some(crate::holes::place_of(statement, node))),
                Stands::Kind {
                    statement, node, ..
                }
                | Stands::Binding {
                    statement, node, ..
                }
                | Stands::LeftOut {
                    statement, node, ..
                } => {
                    return (stands, Some(crate::holes::place_of(statement, node)));
                }
                // A part stands where the hole it is a part of does, which
                // its description keeps (`HoleDescription::at`).
                Stands::Part { .. } => return (stands, None),
                Stands::TypeOf(of)
                | Stands::Unwritten { of, .. }
                | Stands::PrunedFrom(of)
                | Stands::Case { of, .. } => *self.stands.get(of),
            };
        }
    }
}
