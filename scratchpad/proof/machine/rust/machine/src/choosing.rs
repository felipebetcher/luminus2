//! Stability, and the step a settled space takes (Machine.v "stability"
//! and `group_step`).
//!
//! A space is stable where nothing inside it can step and every task
//! blocked inside it waits on a fact made inside its frame, on a fact of a
//! block that has left, or on a cell no step can tell. It settles where it
//! is stable and no space inside it is; only then it takes a step of its
//! own: it gives its body's refusal, commits, or refuses one stuck space.
//!
//! Time, for now as Machine.v: O(every task and space) to tell whether a
//! space is stable.

use rules::Rules;

use crate::spaces::{Failure, SpaceKind};
use crate::task::{State, Wait};
use crate::{Machine, SpaceId};

impl<R: Rules> Machine<R> {
    /// Nothing inside `space` can step, and every task blocked inside it
    /// waits on what nothing outside `home` can tell.
    fn stable_in(&self, space: SpaceId, home: SpaceId) -> bool {
        self.tasks.ids().all(|id| {
            let task = self.task(id);
            if matches!(task.state, State::Waiting(_)) || !self.within(task.space, space) {
                return true;
            }
            match self.waits(id) {
                None => false,
                Some(Wait::Answering | Wait::Waiter) => true,
                Some(Wait::Fact(fact)) => {
                    self.untold(fact) || self.made_inside(home, fact) || self.has_left(fact)
                }
            }
        })
    }

    fn stable(&self, space: SpaceId) -> bool {
        self.stable_in(space, self.frame_of(space))
    }

    /// Stable, with no stable space inside it.
    fn settled(&self, space: SpaceId) -> bool {
        self.stable(space)
            && self
                .spaces
                .ids()
                .all(|inner| !self.strictly(inner, space) || !self.stable(inner))
    }

    /// The spaces a stuck `space` may refuse: those inside it with nothing
    /// open inside, or `space` itself where none is open.
    fn stuck_inside(&self, space: SpaceId) -> Vec<SpaceId> {
        let inner: Vec<SpaceId> = self
            .spaces
            .ids()
            .filter(|inner| self.strictly(*inner, space))
            .collect();
        let leaves: Vec<SpaceId> = inner
            .iter()
            .copied()
            .filter(|leaf| !inner.iter().any(|other| self.strictly(*other, *leaf)))
            .collect();
        if leaves.is_empty() {
            vec![space]
        } else {
            leaves
        }
    }

    /// What the tasks of a space refused as stuck waited on.
    fn waited(&self, space: SpaceId) -> Vec<(crate::Key, Failure)> {
        self.tasks
            .ids()
            .filter(|id| {
                !matches!(self.task(*id).state, State::Waiting(_))
                    && self.within(self.task(*id).space, space)
            })
            .map(|id| {
                let block = self
                    .names
                    .outermost(self.task(id).context.open)
                    .expect("a task works for a block");
                let fact = match self.waits(id) {
                    Some(Wait::Fact(fact)) => Some(fact),
                    _ => None,
                };
                (block, Failure::Stuck(fact))
            })
            .collect()
    }

    /// The step of a settled space; false where it has none.
    pub(crate) fn step_space(&mut self, space: SpaceId) -> bool {
        if !self.settled(space) {
            return false;
        }
        let blocked = self.tasks.ids().any(|id| {
            !matches!(self.task(id).state, State::Waiting(_))
                && self.within(self.task(id).space, space)
        });
        let open = self.spaces.ids().any(|inner| self.strictly(inner, space));
        match (self.space(space).answer, self.space(space).kind) {
            (Some(Err(refusal)), _) => {
                self.end(space, Some(Failure::Refused(refusal)), Err(refusal))
            }
            (None, SpaceKind::Block(_)) => self.refuse_stuck(space),
            (Some(Ok(value)), _) if !blocked && !open => self.keep(space, value),
            _ => self.refuse_stuck(space),
        }
        true
    }

    /// Refuses the stuck space earliest in the text, logging what its
    /// tasks waited on.
    fn refuse_stuck(&mut self, space: SpaceId) {
        let stuck = self.stuck_inside(space);
        let earliest = stuck
            .iter()
            .copied()
            .reduce(|least, other| {
                if self
                    .names
                    .earlier(self.space(other).name, self.space(least).name)
                {
                    other
                } else {
                    least
                }
            })
            .expect("a space refuses one stuck space");
        let mut waited = self.waited(earliest);
        waited.append(&mut self.failures);
        self.failures = waited;
        self.fail(earliest, None);
    }
}
