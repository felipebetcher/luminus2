//! A refused block's errors, read off the roots of its explanation
//! (`scratchpad/kernel-on-machine/engine.md`, section 10). The engine hands
//! the world each root conflict, with the places of the runs it comes
//! from (`Runs::fault`), and the world says it as a fault of the language,
//! a function of the conflict alone. The language says every root error
//! of a definition, in the order of the source (`language/errors.md`, What
//! a run reports): the explanation takes the steps in that order, the
//! earliest place first, so a conflict is met by the latest of the steps
//! it comes from, where what was checked before it stood, and one that
//! rests on a conflict met before it is no root.
//! - **where it stands** is read off what met: a rule's fault keeps the
//!   node or token the rule placed it at, the innermost node whose check
//!   met it (`luminus_checker`, `Asked::node`); two values of one class,
//!   or two decisions of one hole, stand at the latest of the places they
//!   were told from, else at the hole met there; a hole whose solution
//!   would hold itself stands where its maker made it
//!   (`HoleDescription::at`); else it stands at the latest of its places
//!   in its member;
//! - **its member** is the one written where it stands; else the one its
//!   refusal names; else the one written at its latest place; else one
//!   whose fact it waited on or clashed at; else the block's work, said at
//!   its first member. Every root is so a fault of a member, and a refusal
//!   of the engine's, which carries no fault, is said as the refusal it
//!   is (`Wrong::Refused`): no root of a refused block is lost;
//! - **two values the engine took apart at their heads**, with no
//!   equation run (`Met::Unequal` with no refusal: two heads of two keys
//!   met in one class, or two decisions of one hole), are what the
//!   language's equation would refuse, a mismatch (LUS2001);
//! - **a group no step could move** is LUS2002 for the hole its tasks
//!   waited on that stands first in the source (`language/syntax.md`,
//!   What is left out), at the node it stands for or was made at; so is a
//!   hole whose only solution would hold itself. On no hole, it is at the
//!   latest place. What the source leaves out that nothing decides, a
//!   binder a call leaves out or a `_`, is counted apart: the stages after
//!   unification that would find it are not written (`forms/entries.rs`);
//! - **a failure no rule of the core can meet** (a fact's join refused, a
//!   required question that answers otherwise) is a fault of the
//!   elaborator.
//!
//! A member says every root of its own, in the order of the source
//! (`member_errors`); a conflict that rests on another is no root, so an
//! error that follows from another is not said.
//!
//! Time: O(the holes a stuck group waited on), and the chain of what
//! each stands for; O(r log r) for a block's members, r the roots.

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

/// The refusal a root conflict of a refused block is: always a fault of
/// a member, so that every root is said at one.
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
    let ruled = refused.and_then(|refused| checker.fault_of(refused));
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
    let source = |place: luminus_rules::Place| SourcePlace {
        statement: place.statement,
        node: place.node,
    };
    let made = |described: Option<Erased>| Some(source(entry(described?)?.at?));
    // The engine hands the places in the order of the source: the last is
    // the step that met the conflict.
    let latest = conflict.places.last().map(|&place| source(place));
    // Where the conflict stands, read off what met, and what it is: two
    // values of one class where the latest step that told them stands, a
    // hole left open or on a cycle where its maker made it.
    let (stands, said) = match conflict.met {
        Met::Stuck(waited) => {
            let holes: Vec<HoleDescription> = waited
                .iter()
                .filter_map(|waited| match *waited {
                    Waited::Hole(described) => entry(described),
                    Waited::Fact(_) => None,
                })
                .collect();
            match first_in_source(world, &holes) {
                Some(first) => {
                    let wrong = match world.made_at(first.stands).0 {
                        Stands::LeftOut { left, .. } => Wrong::Unwritten(left_open(left)),
                        _ => Wrong::Undecided,
                    };
                    (first.at.map(source), Said::Wrong(wrong))
                }
                None => (None, Said::Wrong(Wrong::Undecided)),
            }
        }
        Met::Unequal {
            hole,
            refused: Some(refusal),
        } => (latest.or_else(|| made(hole)), Said::Refused(refusal)),
        Met::Unequal {
            hole,
            refused: None,
        } => (
            latest.or_else(|| made(hole)),
            Said::Wrong(Wrong::ValuesApart),
        ),
        Met::Unmet {
            given: Err(refusal),
            ..
        }
        | Met::Unanswered {
            refused: refusal, ..
        } => (None, Said::Refused(refusal)),
        Met::Cycle(described) => (made(described), Said::Wrong(Wrong::Undecided)),
        Met::Unmet { .. } | Met::Clash(_) | Met::GivenUp => (None, Said::Wrong(Wrong::Malformed)),
    };
    // Whose it is: the member written where a rule placed it, else where
    // it stands, else the one the rule names, else the one at the latest
    // place its runs come from, else one whose fact it waited on or
    // clashed at; else the block's own work, said at its first member.
    let member = ruled
        .and_then(statement_of)
        .and_then(|statement| world.member_stated_at(statement))
        .or_else(|| world.member_stated_at(stands?.statement))
        .or_else(|| ruled?.member)
        .or_else(|| world.member_stated_at(conflict.places.last()?.statement))
        .or_else(|| fact_member(conflict.met))
        .unwrap_or(Member::of_index(0));
    // the place it is said at: where it stands, else the latest of the
    // conflict's places in that member
    let place = stands.or_else(|| {
        conflict
            .places
            .iter()
            .rev()
            .find(|place| world.member_stated_at(place.statement) == Some(member))
            .map(|&place| source(place))
    });
    let refusal = match said {
        Said::Wrong(wrong) => match place {
            Some(place) => checker.node_fault(member, place, wrong),
            None => checker.member_fault(member, wrong),
        },
        // A refusal that carries no fault, the engine's, is said as the
        // refusal it is.
        Said::Refused(refusal) if checker.fault_of(refusal).is_none() => match place {
            Some(place) => checker.node_fault(member, place, Wrong::Refused(refusal)),
            None => checker.member_fault(member, Wrong::Refused(refusal)),
        },
        Said::Refused(refusal) => match place {
            Some(place) => checker.placed_at_node(refusal, place),
            None => refusal,
        },
    };
    // the member is the one written where the error stands
    let member = checker
        .fault_of(refusal)
        .and_then(statement_of)
        .and_then(|statement| world.member_stated_at(statement))
        .unwrap_or(member);
    checker.of_member(refusal, member)
}

/// What a root conflict is said as, before whose it is: a fault of its
/// own, or a rule's refusal.
enum Said {
    Wrong(Wrong),
    Refused(Refusal),
}

/// The member whose fact a conflict waited on or clashed at.
fn fact_member(met: Met<'_>) -> Option<Member> {
    let of = |fact: luminus_rules::Owned| {
        fact.form::<luminus_checker::MemberFact>()
            .map(|fact| fact.member)
    };
    match met {
        Met::Clash(fact) => of(fact),
        Met::Stuck(waited) => waited.iter().find_map(|waited| match *waited {
            Waited::Fact(fact) => of(fact),
            Waited::Hole(_) => None,
        }),
        _ => None,
    }
}

/// Each member's errors among `errors`, a refused block's roots, each a
/// fault of a member (`refusal_of`): every root of a member, in the order
/// of the source, those no rule placed after the others; none for a member
/// that stands. Two said at one place with one code are one error there
/// (`said.rs`). `members` is how many the block has.
pub(crate) fn member_errors(
    world: &Elaborating<'_>,
    errors: &[Refusal],
    members: usize,
) -> Vec<Vec<Refusal>> {
    let checker = world.world();
    // Where a fault stands: its statement and the byte its node or token
    // begins at, none where no rule placed it.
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
    let mut said = vec![Vec::new(); members];
    for &refusal in errors {
        let member = checker
            .fault_of(refusal)
            .and_then(|fault| fault.member)
            .expect("a root is said as a fault of a member (`refusal_of`)");
        said[member.index()].push((place(refusal), refusal));
    }
    said.into_iter()
        .map(|mut errors: Vec<(Option<(u32, u32)>, Refusal)>| {
            // a stable sort: two at one place stay in the engine's order
            // of its roots, by what met
            errors.sort_by_key(|(place, _)| (place.is_none(), *place));
            errors.into_iter().map(|(_, refusal)| refusal).collect()
        })
        .collect()
}

/// Of `holes`, the one that stands first in the source: by the bytes of
/// the node each stands at, the first given where two are one. A hole one
/// rule alone decides (`decided_by_its_rule`) is passed over where another
/// is among them: its rule waits on what nothing decides, and that is what
/// the group lacks.
fn first_in_source(world: &Elaborating<'_>, holes: &[HoleDescription]) -> Option<HoleDescription> {
    let undecided: Vec<HoleDescription> = holes
        .iter()
        .copied()
        .filter(|hole| !hole.stands.decided_by_its_rule())
        .collect();
    let holes = match undecided.is_empty() {
        true => holes,
        false => &undecided[..],
    };
    let at = |hole: &HoleDescription| {
        let place = hole.at?;
        let statement = *world.syntax().statements.get(place.statement as usize)?;
        let node = luminus_syntax::Node::from_word(place.node)?;
        Some((place.statement, statement.node_bytes(node).start))
    };
    let mut first: Option<(HoleDescription, Option<(u32, u32)>)> = None;
    for hole in holes {
        let place = at(hole);
        let earlier = match (&first, place) {
            (None, _) => true,
            (Some((_, None)), Some(_)) => true,
            (Some((_, Some(least))), Some(place)) => place < *least,
            (Some(_), None) => false,
        };
        if earlier {
            first = Some((*hole, place));
        }
    }
    first.map(|(hole, _)| hole)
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
                Stands::Within { place, .. } => return (stands, Some(place)),
                // A part stands where the hole it is a part of does, which
                // its description keeps (`HoleDescription::at`).
                Stands::Part { .. } => return (stands, None),
                Stands::TypeOf(of)
                | Stands::Said(of)
                | Stands::Unwritten { of, .. }
                | Stands::PrunedFrom(of)
                | Stands::Case { of, .. } => *self.stands.get(of),
            };
        }
    }
}
