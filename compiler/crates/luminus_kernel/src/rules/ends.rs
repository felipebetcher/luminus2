//! What a block owes where it ends.
//!
//! The rules log what each body does as they type it: what it runs
//! (`count.rs`, the reasons), what it mentions of its own cycle
//! (`termination.rs`) and where it holds what may not end (`holds.rs`).
//! Whoever writes the block searches with those logs and states what it
//! found: whether each definition is an action, the lists its calls go
//! down by, the places it holds. The check keeps the logs of every
//! statement that ended, and where the block ends it holds each
//! statement against them, so nothing stated stands unchecked.
//!
//! Time: O(the logs kept), and for a definition that holds places the
//! product of those logged and those stated (`stated_holds`). Space: the
//! logs of the block.

use luminus_terms::{Declaration, Holds, Member, Read};

use crate::oracle::admit::Refused;
use crate::rules::action::Reason;
use crate::rules::check::Check;
use crate::rules::copies::Cycles;
use crate::rules::holds::HoldsQuestion;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::termination::CycleMention;
use crate::rules::typed::Work;
use crate::rules::value::Environment;

/// What the statements that ended logged, kept until the block ends.
#[derive(Default)]
pub(crate) struct Ended {
    reasons: Vec<(Member, Reason)>,
    not_ending: Vec<(Member, Holds)>,
    mentions: Vec<CycleMention>,
}

/// What a statement logged, for whoever searches with it.
pub struct StatementLogged {
    /// Each reason for a member to be an action.
    pub reasons: Vec<(Member, Reason)>,
    /// Each place a body held what may not end, with its definition.
    pub not_ending: Vec<(Member, Holds)>,
    /// What the bodies held of definitions whose places were not stated
    /// yet.
    pub asked: Vec<HoldsQuestion>,
    /// The mentions of definitions whose cycle was not whole.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub mentions: Result<Vec<CycleMention>, Wrong>,
}

impl Check<'_> {
    /// The statement in work ended with its bodies typed: what it logged,
    /// which the check keeps for the end of the block. A reason no
    /// function of another member stood around is of `defining`, the
    /// member the statement defines.
    pub fn statement_ends(&mut self, defining: Option<Member>) -> StatementLogged {
        let reasons: Vec<(Member, Reason)> = self
            .take_reasons()
            .into_iter()
            .filter_map(|(of, reason)| Some((of.or(defining)?, reason)))
            .collect();
        let not_ending = self.take_not_ending();
        let asked = self.take_asked();
        let mentions = self.take_mentions();
        self.ended.reasons.extend_from_slice(&reasons);
        self.ended.not_ending.extend_from_slice(&not_ending);
        if let Ok(mentions) = &mentions {
            self.ended.mentions.extend_from_slice(mentions);
        }
        StatementLogged {
            reasons,
            not_ending,
            asked,
            mentions,
        }
    }

    /// The statement in work failed: what it logged is dropped with it.
    pub fn statement_dropped(&mut self) {
        self.take_reasons();
        self.take_not_ending();
        self.take_asked();
        let _ = self.take_mentions();
    }

    /// Holds what the block in work states of each definition against
    /// what its statements logged: how it ends, what it holds that may
    /// not end, whether it is an action, and that no instance binder
    /// grows around a cycle.
    ///
    /// # Errors
    ///
    /// The first statement that does not stand, with its member.
    pub fn block_stated(&mut self) -> Result<(), Refused> {
        let members: Vec<Member> = match &self.work {
            Work::Writer(writer) => writer.members().collect(),
            Work::Frozen(_) => return Ok(()),
        };
        let ended = std::mem::take(&mut self.ended);
        let refused = |member| {
            move |reason| Refused {
                member: Some(member),
                reason,
            }
        };
        let mut instances = Cycles::default();
        for mention in &ended.mentions {
            for handed in &mention.handed {
                instances.hands(
                    (mention.caller, handed.from),
                    (mention.callee, handed.to),
                    handed.grows,
                    mention.caller,
                );
            }
        }
        for member in members {
            let Some(Declaration::Definition { type_, .. }) = self.work.declaration(member) else {
                continue;
            };
            self.stated_termination(member, &ended.mentions)
                .map_err(refused(member))?;
            self.stated_holds(member, &ended.not_ending)
                .map_err(refused(member))?;
            let mut reasons: Vec<Reason> = ended
                .reasons
                .iter()
                .filter(|(of, _)| *of == member)
                .map(|(_, reason)| *reason)
                .collect();
            // Its type is a reason of its own, read off the type it
            // declares.
            let by_type = self
                .evaluate(type_, Environment::EMPTY)
                .map_err(Refusal::from)
                .and_then(|type_| self.acts_by_type(type_))
                .map_err(|refusal| match refusal {
                    Refusal::Wrong(reason) | Refusal::Differs(reason, _) => reason,
                    Refusal::Stuck(_) => Wrong::Malformed,
                })
                .map_err(refused(member))?;
            if by_type {
                reasons.push(Reason::Own);
            }
            self.stated_action(member, &reasons)
                .map_err(refused(member))?;
        }
        if let Some(&member) = instances.growing().first() {
            return Err(refused(member)(Wrong::InstanceGrows));
        }
        Ok(())
    }
}
