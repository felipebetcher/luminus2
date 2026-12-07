//! Termination where a cycle closes: the mentions logged, compared with
//! the lists the block states (`stated_termination`), and what each
//! member holds that may not end.
//!
//! Time: O(the mentions logged). Space: what is taken of the log.

use crate::admission::check::Check;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_typing::termination::arguments::goes_down;
use luminus_rules_typing::termination::recursion::CycleMention;
use luminus_terms::Declaration;
use luminus_terms::Member;
use luminus_terms::Read;

impl<'s> Check<'s> {
    /// Says that the rules stand at another position of the block than
    /// before: a cycle of calls was closed, or a type or a body written
    /// elsewhere is taken up. What was kept of a read of a member of the
    /// block in work is forgotten, since its declaration and whether it
    /// unfolds may not be the same (`answers.rs`).
    pub(crate) fn position_moved(&mut self) {
        self.converting().position_moved_here();
    }

    /// Checks the mentions logged for a member of the block in work
    /// against the lists the block states.
    ///
    /// # Errors
    ///
    /// `Recursion` where a mention goes to a definition whose cycle was
    /// whole later, or to one of its own cycle and is no call that is
    /// smaller (a mention of what is no definition where the block ends
    /// asks nothing); `Position` where the member's body was not written
    /// before its cycle was whole.
    pub(crate) fn stated_termination(
        &self,
        member: Member,
        mentions: &[CycleMention],
    ) -> Result<(), Wrong> {
        let root = &&self.writer;
        let Some(_) = root.declaration(member).and_then(Declaration::definition) else {
            return Ok(());
        };
        let own = root.termination(member).ok_or(Wrong::Position)?;
        let written = root.written(member).ok_or(Wrong::Position)?;
        if written.defined >= own.closed {
            return Err(Wrong::Position);
        }
        for mention in mentions.iter().filter(|mention| mention.caller == member) {
            // A member declared ahead that is written a `type`, or left
            // with no body, never unfolds, and closes no cycle.
            let Some(_) = root
                .declaration(mention.callee)
                .and_then(Declaration::definition)
            else {
                continue;
            };
            let other = root.termination(mention.callee).ok_or(Wrong::Recursion)?;
            if other.closed < own.closed {
                continue;
            }
            let smaller = other.closed == own.closed
                && mention
                    .call
                    .as_deref()
                    .is_some_and(|passed| goes_down(&own.order, &other.order, passed));
            if !smaller {
                return Err(Wrong::Recursion);
            }
        }
        Ok(())
    }
}
