//! A refused block's errors, read off the roots of its explanation
//! (`scratchpad/kernel-on-machine/engine.md`, section 10). The engine hands
//! the world each root conflict, with the places of the runs it comes
//! from, the least first (`Runs::fault`), and the world says it as a fault
//! of the language, a function of the conflict alone:
//! - **its member** is the one written at the statement of its least
//!   place; with no place, the one its refusal names; else it is the
//!   block's;
//! - **its place** is the node or token a rule placed it at while the
//!   hole lived; for two values the language's equation refused, the node
//!   of the hole met there; else its least place, the innermost
//!   `Elaborate` it was met under;
//! - **a group no step could move** is LUS2002 for the hole its tasks
//!   waited on that stands first in the source (`language/syntax.md`,
//!   What is left out), at the node it stands for or was made at; so is a
//!   hole whose only solution would hold itself. On no hole, it is at the
//!   least place. What the source leaves out that nothing decides, a
//!   binder a call leaves out or a `_`, is counted apart: the stages after
//!   unification that would find it are not written (`forms/entries.rs`);
//! - **a failure no rule of the core can meet** (a fact's join refused, a
//!   required question that answers otherwise) is a fault of the
//!   elaborator, at the least place.
//!
//! Of a member's errors, the least by its place in the source is its own
//! (`member_errors`).
//!
//! Time: O(the holes a stuck group waited on), and the chain of what
//! each stands for; O(the errors) for a block's members.

use luminus_checker::Wrong;
use luminus_rules::{Conflict, Erased, Met, Refusal, Waited};
use luminus_terms::{Member, SourcePlace};

use crate::Elaborating;
use crate::holes::{Described, DescribedDecided, HoleDescription, Left, Stands};

/// What the source leaves out that nothing decides is counted apart as:
/// the stages after unification that would find it are not written.
fn left_open(left: Left) -> &'static str {
    match left {
        Left::Binder { .. } | Left::Key { .. } => "a binder left out that unification leaves open",
        Left::Hole => "a `_` that unification leaves open",
        Left::NoValue => "a block with no value at a type of no one value",
    }
}

/// The statement a fault stands at, where a rule placed it.
fn statement_of(fault: luminus_checker::Fault) -> Option<u32> {
    fault
        .node()
        .map(|place| place.statement)
        .or_else(|| fault.token().map(|place| place.statement))
}

/// The refusal a root conflict of a refused block is.
pub(crate) fn refusal_of(world: &Elaborating<'_>, conflict: Conflict<'_>) -> Refusal {
    let checker = world.world();
    let refused = match conflict.met {
        Met::Unmet {
            given: Err(refusal),
            ..
        }
        | Met::Unequal {
            refused: Some(refusal),
            ..
        }
        | Met::Unanswered {
            refused: refusal, ..
        } => Some(refusal),
        _ => None,
    };
    // A rule's refusal says more than the places its run read, which hold
    // what other members told: its member is the one written where the
    // rule placed it, else the one it names, else the one at the least
    // place.
    let ruled = refused.and_then(|refused| checker.fault_of(refused));
    let member = ruled
        .and_then(statement_of)
        .and_then(|statement| world.member_stated_at(statement))
        .or_else(|| ruled?.member)
        .or_else(|| world.member_stated_at(conflict.places.first()?.statement));
    let Some(member) = member else {
        return checker.block_fault(None, Wrong::Malformed);
    };
    // the least of the conflict's places in that member
    let node = conflict
        .places
        .iter()
        .find(|place| world.member_stated_at(place.statement) == Some(member))
        .map(|place| SourcePlace {
            statement: place.statement,
            node: place.node,
        });
    let at = |place: Option<SourcePlace>, wrong| match place {
        Some(place) => checker.node_fault(member, place, wrong),
        None => checker.member_fault(member, wrong),
    };
    let entry = |described: Erased| -> Option<HoleDescription> {
        let handle = described
            .read::<Described>()
            .map(|described| described.0)
            .or_else(|| {
                described
                    .read::<DescribedDecided>()
                    .map(|described| described.0)
            })?;
        Some(*world.described.get(handle))
    };
    let made = |described: Option<Erased>| world.made_at(entry(described?)?.stands).1;
    if std::env::var_os("LUMINUS_TRACE").is_some() {
        eprintln!("TRACE conflict {:?}", conflict.met);
    }
    let refusal = match conflict.met {
        Met::Stuck(waited) => {
            let holes: Vec<Stands> = waited
                .iter()
                .filter_map(|waited| match *waited {
                    Waited::Hole(described) => entry(described).map(|entry| entry.stands),
                    Waited::Fact(_) => None,
                })
                .collect();
            match first_in_source(world, &holes) {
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
            }
        }
        Met::Unequal { hole, refused } => match (refused, made(hole).or(node)) {
            (Some(refusal), Some(place)) => checker.placed_at_node(refusal, place),
            (Some(refusal), None) => refusal,
            (None, place) => at(place, Wrong::Malformed),
        },
        Met::Unmet {
            given: Err(refusal),
            ..
        }
        | Met::Unanswered {
            refused: refusal, ..
        } => match node {
            Some(place) => checker.placed_at_node(refusal, place),
            None => refusal,
        },
        Met::Cycle(described) => at(made(described).or(node), Wrong::Undecided),
        Met::Unmet { .. } | Met::Clash(_) | Met::GivenUp => at(node, Wrong::Malformed),
    };
    // the member is the one written where the error stands
    let member = checker
        .fault_of(refusal)
        .and_then(statement_of)
        .and_then(|statement| world.member_stated_at(statement))
        .unwrap_or(member);
    checker.of_member(refusal, member)
}

/// Each member's error among `errors`, a refused block's: of those that
/// name it, the least by its place in the source; none where none names
/// it, a member that stands. `members` is how many the block has.
pub(crate) fn member_errors(
    world: &Elaborating<'_>,
    errors: &[Refusal],
    members: usize,
) -> Vec<Option<Refusal>> {
    let checker = world.world();
    let place = |refusal: Refusal| {
        let fault = checker.fault_of(refusal)?;
        let (statement, bytes) = match (fault.node(), fault.token()) {
            (Some(place), _) => {
                let node = luminus_syntax::Node::from_word(place.node)?;
                let statement = world.syntax().statements[place.statement as usize];
                (place.statement, statement.node_bytes(node).start)
            }
            (None, Some(place)) => {
                let token = luminus_syntax::Token::from_word(place.token)?;
                let statement = world.syntax().statements[place.statement as usize];
                (place.statement, statement.token_bytes(token).start)
            }
            (None, None) => return None,
        };
        Some((statement, bytes))
    };
    let mut said: Vec<Option<Least>> = vec![None; members];
    for &refusal in errors {
        let Some(member) = checker.fault_of(refusal).and_then(|fault| fault.member) else {
            continue;
        };
        let here = place(refusal);
        let earlier = match said[member.index()] {
            None => true,
            Some(Least { place: None, .. }) => here.is_some(),
            Some(Least {
                place: Some(least), ..
            }) => here.is_some_and(|here| here < least),
        };
        if earlier {
            said[member.index()] = Some(Least {
                place: here,
                refusal,
            });
        }
    }
    said.into_iter().map(|said| Some(said?.refusal)).collect()
}

/// The error of a member least by place so far: where it stands, its
/// statement and the byte its node or token begins at, none where no rule
/// placed it; and the error.
#[derive(Clone, Copy)]
struct Least {
    place: Option<(u32, u32)>,
    refusal: Refusal,
}

/// Of the holes that stand for `holes`, what the one that stands first in
/// the source stands for: by the bytes of the node each stands for or was
/// made at, the first given where two are one. A hole one rule alone
/// decides (`decided_by_its_rule`) is passed over where another is among
/// them: its rule waits on what nothing decides, and that is what the
/// group lacks.
fn first_in_source(world: &Elaborating<'_>, holes: &[Stands]) -> Option<Stands> {
    let undecided: Vec<Stands> = holes
        .iter()
        .copied()
        .filter(|stands| !stands.decided_by_its_rule())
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
    for &stands in holes {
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
    /// The first member written at `statement`: a fault there is its.
    fn member_stated_at(&self, statement: u32) -> Option<Member> {
        self.syntax
            .frame
            .members
            .iter()
            .position(|laid| laid.written_by(statement))
            .map(Member::of_index)
    }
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
