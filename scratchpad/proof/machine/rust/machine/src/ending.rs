//! A space ends (Machine.v "a group ends"): it fails, or is refused, or
//! it commits into the space around it.
//!
//! Time, for now as Machine.v: O(every task and space) to clear a space
//! or to move what is inside it.

use rules::{Answer, Reason, Reply, Rules, ValueId};

use crate::names::{Context, Place};
use crate::spaces::{Failure, SpaceKind};
use crate::task::{Opening, State};
use crate::{Machine, SpaceId, TaskId};

impl<R: Rules> Machine<R> {
    /// The task waiting for `space` goes on with `answer` (Machine.v
    /// `resume`). After an attempt it goes on from the frame as it was when
    /// it opened it, at `at`, where a committed attempt's body ended, or
    /// where it waited. After a round it reads the answer as its question
    /// passes it, one step on from where it asked.
    fn resume_waiter(&mut self, waiter: TaskId, space: SpaceId, answer: Answer, at: Option<Place>) {
        match self.task_mut(waiter).openings.pop() {
            Some(Opening::Attempt {
                space: opened,
                snapshot,
                waiter: context,
                around,
                caller,
            }) => {
                assert_eq!(opened, space, "the waiter waits for this space");
                let live = self.task(waiter).frames[caller].rule;
                self.rules.remove(&mut self.frames, live);
                let task = self.task_mut(waiter);
                task.frames.truncate(caller + 1);
                task.frames[caller].rule = snapshot;
                task.context = context;
                if let Some(place) = at {
                    task.context.place = place;
                }
                task.space = around;
                task.state = State::Resume(Reply::Ended(answer));
            }
            Some(Opening::Round {
                space: round,
                question,
                asker,
            }) => {
                assert_eq!(round, space, "the waiter waits for this round");
                let passed = self.passed(question, answer);
                let place = self.names.advance(asker.place);
                let task = self.task_mut(waiter);
                task.context = Context { place, ..asker };
                task.state = State::Resume(Reply::Answer(passed));
            }
            _ => unreachable!("the waiter's last opening is what it waits for"),
        }
        self.ready(waiter);
    }

    /// `space` and everything inside it gone; the task waiting for `space`
    /// stays (Machine.v `cleared`).
    fn clear(&mut self, space: SpaceId) {
        let tasks: Vec<TaskId> = self.tasks.ids().collect();
        for id in tasks {
            if !self.within(self.task(id).space, space) {
                continue;
            }
            // The task that opened `space` stays as its waiter; what it ran
            // inside goes.
            let waits_here = self.task(id).openings.iter().position(|opening| matches!(opening, Opening::Attempt { space: opened, .. } if *opened == space));
            match waits_here {
                Some(index) => {
                    let task = self.task_mut(id);
                    let dropped: Vec<Opening> = task.openings.drain(index + 1..).collect();
                    let Opening::Attempt { caller, .. } = task.openings[index] else {
                        unreachable!()
                    };
                    let frames: Vec<_> = task
                        .frames
                        .drain(caller + 1..)
                        .map(|frame| frame.rule)
                        .collect();
                    task.state = State::Waiting(space);
                    for frame in frames {
                        self.rules.remove(&mut self.frames, frame);
                    }
                    for opening in dropped {
                        if let Opening::Attempt { snapshot, .. } = opening {
                            self.rules.remove(&mut self.frames, snapshot);
                        }
                    }
                    let Opening::Attempt { around, .. } = self.task(id).openings[index] else {
                        unreachable!()
                    };
                    self.task_mut(id).space = around;
                }
                None => self.remove_task(id),
            }
        }
        let spaces: Vec<SpaceId> = self.spaces.ids().collect();
        let inside: Vec<SpaceId> = spaces
            .into_iter()
            .filter(|inner| self.within(*inner, space))
            .collect();
        for inner in &inside {
            self.unindex_space(*inner);
            self.spaces.remove(*inner);
        }
        self.items.retain(|item| !inside.contains(&item.space));
        let dropped: Vec<_> = self
            .asides
            .extract_if(.., |(trial, _)| inside.contains(trial))
            .collect();
        for (_, saved) in dropped {
            self.forget(saved);
        }
        self.wake_answering();
    }

    /// A space ends refused: it is cleared, and the attempt gets `answer`.
    /// What a block's try met goes to the log (Machine.v `ended`).
    pub(crate) fn end(&mut self, space: SpaceId, why: Option<Failure>, answer: Answer) {
        let (kind, waiter) = (self.space(space).kind, self.space(space).waiter);
        // A trial's frame gets back what the trial took from it.
        let set_aside = self
            .asides
            .iter()
            .position(|(trial, _)| *trial == space)
            .map(|at| self.asides.remove(at).1);
        self.clear(space);
        if let Some(saved) = set_aside {
            self.give_back(saved);
        }
        match (kind, why) {
            (SpaceKind::Try(block), Some(why)) => self.failures.push((block, why)),
            (SpaceKind::Block(question), why) => {
                self.verdicts.push((question, answer));
                self.wake_block(self.block_key_of(question));
                if let Some(why) = why {
                    let block = self.block_key_of(question);
                    self.failures.push((block, why));
                }
            }
            _ => {}
        }
        if let Some(waiter) = waiter {
            self.resume_waiter(waiter, space, answer, None);
        }
    }

    /// A round whose answer moved what it assumes, to `assumed`: it is
    /// cleared, and the next round starts at the same place from `assumed`
    /// (Machine.v `again`).
    pub(crate) fn restart_round(&mut self, round: SpaceId, assumed: ValueId) {
        let space = self.space(round);
        let (name, around, waiter) = (space.name, space.around, space.waiter);
        let SpaceKind::Round {
            question,
            key,
            start,
            ..
        } = space.kind
        else {
            unreachable!("a round starts again")
        };
        self.clear(round);
        let restarted = self.add_space(crate::spaces::Space::new(
            name,
            around,
            SpaceKind::Round {
                question,
                key,
                assumed,
                start,
            },
        ));
        self.space_mut(restarted).waiter = waiter;
        if let Some(waiter) = waiter {
            let task = self.task_mut(waiter);
            task.state = State::Waiting(restarted);
            if let Some(Opening::Round { space, .. }) = task.openings.last_mut() {
                *space = restarted;
            }
        }
        self.start_round(restarted);
    }

    /// A space fails, or is refused as stuck: the attempt gets the one
    /// fixed refusal (Machine.v `drop`).
    pub(crate) fn fail(&mut self, space: SpaceId, why: Option<Failure>) {
        self.end(space, why, Self::refused(Reason::Conflicted));
    }

    /// A conflict, met in `space`: the attempt it is in fails (Machine.v
    /// `conflict`).
    pub(crate) fn conflict(&mut self, space: SpaceId, why: Failure) {
        let attempt = self.attempt_of(space);
        self.fail(attempt, Some(why));
    }

    /// A space committed: its layer joined into the space around, fact by
    /// fact; its holes and what is still inside it go there (Machine.v
    /// `keep`). Where a join refuses, the space around fails.
    pub(crate) fn keep(&mut self, space: SpaceId, value: ValueId) {
        let around = self.space(space).around.expect("Root never commits");
        for (fact, told) in self.space(space).layer.entries() {
            if !self.told_in(around, fact, told) {
                return self.conflict(around, Failure::Conflict(fact, told));
            }
        }
        let made = std::mem::take(&mut self.space_mut(space).made);
        self.space_mut(around).made.extend(made.iter().copied());
        for cell in &made {
            self.makers.insert(*cell, around);
        }
        for cell in made {
            self.wake(crate::Fact::Made(cell));
        }
        let tasks: Vec<TaskId> = self.tasks.ids().collect();
        for id in tasks {
            let task = self.task_mut(id);
            if task.space == space {
                task.space = around;
            }
            for opening in &mut task.openings {
                if let Opening::Attempt {
                    around: waiter_space,
                    ..
                } = opening
                    && *waiter_space == space
                {
                    *waiter_space = around;
                }
            }
        }
        let spaces: Vec<SpaceId> = self.spaces.ids().collect();
        for inner in spaces {
            if self.space(inner).around == Some(space) {
                self.space_mut(inner).around = Some(around);
            }
        }
        for item in &mut self.items {
            if item.space == space {
                item.space = around;
                item.task.space = around;
            }
        }
        self.unindex_space(space);
        let committed = self.spaces.remove(space).expect("a live space");
        self.recount_inside(around);
        // A kept trial's frame forgets what was set aside.
        if let Some(at) = self.asides.iter().position(|(trial, _)| *trial == space) {
            let (_, saved) = self.asides.remove(at);
            self.forget(saved);
        }
        self.wake_answering();
        let at = matches!(committed.kind, SpaceKind::Attempt | SpaceKind::Try(_))
            .then_some(committed.ended_at);
        if let Some(waiter) = committed.waiter {
            self.resume_waiter(waiter, space, Ok(value), at);
        }
    }
}
