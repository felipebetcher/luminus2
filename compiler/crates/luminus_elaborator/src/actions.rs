//! Which definitions of a block are actions (`language/theory.md`, rule 6
//! of Rules), found once for the whole block.
//!
//! While a body is walked, a member of the cycle whose answer is not
//! known is read as no action, and the rules say where they leaned on
//! that (`luminus_kernel`, `action.rs`). When every body is walked, the
//! reasons the rules found are a graph: a member has a reason of its own,
//! or one for each member of the block it mentions where it runs. The
//! actions are the members a reason of its own reaches backwards along
//! those mentions, and one breadth-first walk from the members with a
//! reason of their own finds them all, with the rank the kernel checks:
//! one more than the rank of the member reached from. This is the closure
//! of Horn clauses of one premise, in time linear in the clauses (Dowling
//! and Gallier, "Linear-time algorithms for testing the satisfiability of
//! propositional Horn formulae", 1984), not a round over the bodies for
//! each member found.
//!
//! The block then stands as it was written, unless a rule read the value
//! of a call that the answer makes a new value: such a binding was
//! written as standing for its call. Only then is the block elaborated a
//! second time, with the answer given from the start, as Koka infers a
//! recursive group under assumed types and checks them after
//! (`inferDefGroup`, `src/Type/Infer.hs`). The second pass is the last:
//! where its own answer differs, the definition is refused.
//!
//! Time: O(members + mentions) for the answer, and the elaboration of the
//! block once, or twice in the case above. Space: one entry for each
//! mention of a member of the block where code runs.

use std::num::NonZeroU32;

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_kernel::Reason;
use luminus_terms::{Acts, Declaration, Member, Read};

use crate::elaboration::Ck;

/// What the end of a block answers.
pub(crate) enum Answer {
    /// The block stands as written, with what each member is stated on
    /// it.
    Stands,
    /// A rule leaned on a member that is an action: the block is to be
    /// elaborated again, with each member stated so.
    Again(Vec<bool>),
}

/// States on each definition of the block whether it is an action, from
/// the reasons its walk found, and answers whether the block stands.
/// `whole` says every statement was elaborated.
pub(crate) fn settle(check: &mut Ck<'_>, whole: bool) -> Answer {
    let run = check.run_mut();
    let count = run.places.len();
    let mut rank: Vec<u32> = vec![0; count];
    let mut users: Vec<Vec<u32>> = vec![Vec::new(); count];
    let mut reached: Vec<u32> = Vec::new();
    let own = |member: Member, rank: &mut Vec<u32>, reached: &mut Vec<u32>| {
        if rank[member.index()] == 0 {
            rank[member.index()] = 1;
            reached.push(member.index() as u32);
        }
    };
    for (&member, &acts) in &run.decided {
        if acts {
            own(member, &mut rank, &mut reached);
        }
    }
    for (member, reasons) in &run.reasons {
        for reason in reasons {
            match reason {
                Reason::Own => own(*member, &mut rank, &mut reached),
                Reason::Member(mentioned) => {
                    users[mentioned.index()].push(member.index() as u32);
                }
            }
        }
    }
    let mut next = 0;
    while let Some(&member) = reached.get(next) {
        next += 1;
        for &user in &users[member as usize] {
            if rank[user as usize] == 0 {
                rank[user as usize] = rank[member as usize] + 1;
                reached.push(user);
            }
        }
    }
    let acts: Vec<bool> = rank.iter().map(|rank| *rank > 0).collect();

    if let Some(stated) = run.proposal.clone() {
        // The second pass was written under the answer of the first. A
        // statement that failed left no reason, and says why itself.
        for (index, found) in acts.iter().enumerate().filter(|_| whole) {
            if stated.get(index) != Some(found) {
                run.diagnostics.push(Diagnostic::new(
                    Code::CannotInfer,
                    run.places[index],
                    Message::new(
                        "whether this definition is an action depends on what the answer makes of its own body",
                    ),
                ));
            }
        }
    } else {
        let provisional = std::mem::take(&mut check.run_mut().provisional);
        let leaned = provisional.iter().any(|&local| {
            check.relied(local)
                && check
                    .provisional(local)
                    .iter()
                    .any(|member| acts[member.index()])
        });
        if leaned {
            return Answer::Again(acts);
        }
    }

    let run = check.run_mut();
    for (member, place) in std::mem::take(&mut run.leans) {
        if acts[member.index()] {
            run.diagnostics.push(Diagnostic::new(
                Code::CallIsNoTerm,
                place,
                Message::new(
                    "this calls an action: it gives a new value each time it runs, and nothing runs here",
                ),
            ));
        }
    }
    // A member that is an action has a reason of its own or mentions
    // another: it is among those the walks named.
    let members: Vec<Member> = run
        .decided
        .keys()
        .copied()
        .chain(run.reasons.iter().map(|(member, _)| *member))
        .collect();
    for member in members {
        if let (Some(rank), Some(Declaration::Definition { .. })) = (
            NonZeroU32::new(rank[member.index()]),
            run.builder.declaration(member),
        ) {
            run.builder.set_acts(member, Acts::Yes { rank });
        }
    }
    Answer::Stands
}
