//! Which definitions of a block are actions (`language/theory.md`, rule 6
//! of Rules), found once for the whole block.
//!
//! While a body is walked, a member of the cycle whose answer is not
//! known is read as no action, and the rules say where they leaned on
//! that (`luminus_rules`, `action.rs`). When every body is walked, the
//! reasons the rules found are a graph: a member has a reason of its own,
//! or one for each member of the block it mentions where it runs. The
//! actions are the members a reason of its own reaches backwards along
//! those mentions, and one breadth-first walk from the members with a
//! reason of their own finds them all, with the rank the rules check:
//! one more than the rank of the member reached from. This is the closure
//! of Horn clauses of one premise, in time linear in the clauses (Dowling
//! and Gallier, "Linear-time algorithms for testing the satisfiability of
//! propositional Horn formulae", 1984), not a round over the bodies for
//! each member found.
//!
//! A binding of a call that leans on a member not decided yet has, until
//! the answer, an unknown for its value (`in_front::decided_late`,
//! `Purpose::Late`), so no rule opened it: the answer decides each such
//! binding, a new value or its call, and a comparison that waited on one
//! is asked then, as Agda wakes the constraints of a mutual block blocked
//! on a meta when the meta is solved, at the end of the block
//! (`checkMutual`, `wakeupConstraints`). The block is written once.
//! Nothing that runs after the answer finds a reason, since only
//! comparisons wait for it, so the answer is the least one and final.
//!
//! Time: O(members + mentions) for the answer, and O(1) for each binding
//! decided. Space: one entry for each mention of a member of the block
//! where code runs.

use std::num::NonZeroU32;

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_rules::terms::{Acts, Declaration, Member, Read};
use luminus_rules::{Reason, Wrong};

use crate::layer::Asking;
use luminus_checker_report::blame::said;
use luminus_checker_state::checker::Stop;
use luminus_names::names::Place;

/// States on each definition of the block whether it is an action, from
/// the reasons its walk found, decides each binding that waited for it,
/// and asks again each comparison that waited on one.
pub fn settle(check: &mut Asking<'_>) {
    let (run, writer) = check.below.state_and_rules();
    let count = run.places().len();
    let mut rank: Vec<u32> = vec![0; count];
    let mut users: Vec<Vec<u32>> = vec![Vec::new(); count];
    let mut reached: Vec<u32> = Vec::new();
    let own = |member: Member, rank: &mut Vec<u32>, reached: &mut Vec<u32>| {
        if rank[member.index()] == 0 {
            rank[member.index()] = 1;
            reached.push(member.index() as u32);
        }
    };
    // A member stated an action so far is one by its type alone
    // (`decide_by_type`).
    for member in writer.writer().members() {
        if writer.writer().acts(member).is_some_and(Acts::is_action) {
            own(member, &mut rank, &mut reached);
        }
    }
    for (member, reason) in run.reasons().iter() {
        match reason {
            Reason::Own => own(*member, &mut rank, &mut reached),
            Reason::Member(mentioned) => {
                users[mentioned.index()].push(member.index() as u32);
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
    let rank = rank;
    // A statement reserved in front whose part was never walked stands in
    // a statement that failed, which says why.
    for late in check.logs.late.take() {
        // What waited on the value in its statement was kept apart
        // (`late_comparisons`): its statement's list of waits is gone.
        let unknown = late.unknown();
        luminus_checker_state::checker::unknowns(check).forget_waiting(unknown);
        if let Err(refusal) = check.settle_late(late, &acts) {
            let at = luminus_checker_state::checker::unknowns(check)
                .entry(unknown)
                .place
                .at;
            match Stop::from(refusal) {
                // What its statement left open: the statement failed, and
                // said why.
                Stop::Waits(_) | Stop::Reported => {}
                Stop::Refusal(refused) => said(check, refused, at),
            }
        }
    }
    luminus_checker_state::unknowns::clear_ready(check);
    for kept in check.logs.late_comparisons.take() {
        let owed = kept.owed;
        let compared = luminus_rules::Typing::where_asked(check, &owed.comparison(), |check| {
            crate::unify::owed_at_last(check, owed)
        })
        .and_then(|compared| compared);
        let wrong = match compared {
            Ok(crate::unify::AtLast::Discharged) => continue,
            Ok(crate::unify::AtLast::Apart | crate::unify::AtLast::Waits(_)) => Wrong::Mismatch,
            Err(wrong) => wrong,
        };
        said(check, wrong, kept.place.at);
    }

    let leans = check.take_leans();
    for (leaned, spot) in leans {
        let gives = check.leaned_decided_as(leaned, &acts);
        // A lean is told where the driver said a part stands.
        let place = Place::of_spot(spot)
            .unwrap_or_else(|| luminus_checker_state::checker::standing_place(check));
        let run = &mut check.state;
        if gives {
            run.say(Diagnostic::new(
                Code::CallIsNoTerm,
                place,
                Message::new(
                    "this calls an action: it gives a new value each time it runs, and nothing runs here",
                ),
            )
            .found_by("theory.md#rules"));
        }
    }
    // Every definition is decided now: an action at its rank, or none.
    let members: Vec<Member> = check.writer().members().collect();
    for member in members {
        if let Some(Declaration::Definition { .. }) = check.writer().declaration(member) {
            let acts =
                NonZeroU32::new(rank[member.index()]).map_or(Acts::No, |rank| Acts::Yes { rank });
            check.rules.state_acts(member, acts);
        }
    }
}
