//! Termination where a cycle closes: the mentions logged, compared with
//! the lists the block states (`stated_termination`), and what each
//! member holds that may not end.
//!
//! Time: O(the mentions logged). Space: what is taken of the log.

use crate::check::Check;
use crate::typing::termination::CycleMention;
use crate::typing::termination::Handed;
use crate::typing::termination::Passed;
use crate::typing::termination::goes_down;
use crate::value::Local;
use crate::value::Value;
use crate::work::run::Wrong;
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
        self.state
            .region_mut()
            .position_moved(&mut self.conversion_memos);
    }

    /// The mentions logged since they were last taken, in the order
    /// typed. No body is in work after.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn take_mentions(&mut self) -> Result<Vec<CycleMention>, Wrong> {
        self.recursion.callers.clear();
        self.recursion.callee = None;
        // What an argument is of the parameters is read now, when what
        // the statement left open is filled: an argument a call leaves
        // out is an unknown where the call is typed.
        for (mention, parameters, arguments, instances) in std::mem::take(&mut self.recursion.calls)
        {
            let parameters = self.recursion.parameters[parameters].clone();
            let passed = self.read_later(&arguments, &parameters)?;
            self.recursion.mentions[mention].call = Some(passed);
            self.recursion.mentions[mention].handed = self.handed(&instances, &parameters)?;
        }
        self.recursion.parameters.clear();
        self.recursion.stands_for.clear();
        self.recursion.joins_walked.clear();
        self.recursion.begun_bodies.clear();
        self.recursion.bodies_from = self.recursion.begun;
        self.recursion.begun_labels.clear();
        Ok(std::mem::take(&mut self.recursion.mentions))
    }

    /// The places the bodies held what may not end, each with its
    /// definition, since they were last taken.
    pub(crate) fn take_not_ending(&mut self) -> Vec<(Member, luminus_terms::Holds)> {
        std::mem::take(&mut self.recursion.not_ending)
    }

    /// What the bodies held of definitions whose places were not stated
    /// yet, since they were last taken.
    pub(crate) fn take_asked(&mut self) -> Vec<crate::typing::holds::HoldsQuestion> {
        std::mem::take(&mut self.recursion.asked)
    }

    /// Each instance binder among `parameters` that the argument of an
    /// instance binder names, read when the mentions are taken: the
    /// argument is that binder itself, a binding opening to its value, or
    /// a piece of it, which do not grow; or it grows from it
    /// (`language/values.md`, Keys). O(each argument).
    fn handed(
        &mut self,
        instances: &[(u32, Value)],
        parameters: &[Local],
    ) -> Result<Box<[Handed]>, Wrong> {
        let mut handed = Vec::new();
        for &(to, value) in instances {
            // A piece of a binder is smaller than it: a cycle that hands
            // pieces on makes as many copies as the value has levels.
            if let Passed::Piece(from) = self.passed(value, parameters)?
                && self.is_constant(parameters[from as usize])
            {
                handed.push(Handed {
                    from,
                    to,
                    grows: false,
                });
                continue;
            }
            let mut itself = self.state.force(&self.work, value)?;
            while let Value::Local(local) = itself
                && let Some(bound) = self.state.opened_local(local)
            {
                itself = self.state.force(&self.work, bound)?;
            }
            for local in self.locals_named(value)? {
                let Some(from) = parameters.iter().position(|parameter| *parameter == local) else {
                    continue;
                };
                if !self.is_constant(local) {
                    continue;
                }
                handed.push(Handed {
                    from: from as u32,
                    to,
                    grows: !matches!(itself, Value::Local(named) if named == local),
                });
            }
        }
        Ok(handed.into())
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
        let root = &self.work;
        let Some(Declaration::Definition { .. }) = root.declaration(member) else {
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
            let Some(Declaration::Definition { .. }) = root.declaration(mention.callee) else {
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
