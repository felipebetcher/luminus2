//! A space ends (Machine.v "a group ends"): it fails, or is refused, or
//! it commits into the space around it.
//!
//! Time, for now as Machine.v: O(every task and space) to clear a space
//! or to move what is inside it.

use luminus_rules::Runs;
use luminus_rules::{Answer, Met, Reason, Reply, Rules, ValueId};

use crate::names::{Key, Open, Place};
use crate::spaces::{Failure, SpaceKind};
use crate::task::{Opening, State};
use crate::{Machine, SpaceId, TaskId};

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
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
                self.enlist(waiter);
            }
            Some(Opening::Round {
                space: round,
                question,
                asker,
            }) => {
                assert_eq!(round, space, "the waiter waits for this round");
                let passed = self.passed(question, answer);
                self.takes(waiter, asker, Reply::Answer(passed), crate::task::At::Next);
            }
            _ => unreachable!("the waiter's last opening is what it waits for"),
        }
        self.ready(waiter);
    }

    /// `space` and everything inside it gone; the task waiting for `space`
    /// stays (Machine.v `cleared`). The trials inside it end with it.
    fn clear(&mut self, space: SpaceId) {
        let inside = self.subtree(space);
        self.forget_trails_inside(&inside);
        let tasks: Vec<TaskId> = inside
            .iter()
            .flat_map(|inner| self.members_of(*inner))
            .collect();
        for id in tasks {
            let waits_here = self.task(id).openings.iter().any(|opening| matches!(opening, Opening::Attempt { space: opened, .. } if *opened == space));
            if waits_here {
                self.leave_waiting(id, space);
            } else {
                self.remove_task(id);
            }
        }
        for inner in &inside {
            self.uncount_script(*inner);
            self.touch_space(*inner);
            self.unindex_space(*inner);
            self.spaces.remove(*inner);
        }
        self.wake_answering();
    }

    /// A space ends refused: it is cleared, and the attempt gets `answer`.
    /// What a block's try met goes to the log (Machine.v `ended`), and so
    /// does what an attempt opened in the order of the source met, under
    /// the block whose work it is: its steps go in one order, so the
    /// conflict it met is the first in the source. No step reads the log.
    pub(crate) fn end(&mut self, space: SpaceId, why: Option<(Failure, Open)>, answer: Answer) {
        let (kind, waiter) = (self.space(space).kind, self.space(space).waiter);
        let in_order = matches!(kind, SpaceKind::Attempt) && self.opened_in_order(space);
        let logged_under = in_order.then(|| self.block_around(space)).flatten();
        // A trial's frame gets back what the trial took from it.
        if matches!(kind, SpaceKind::Trial) {
            self.fail_trial(space);
        } else {
            self.clear(space);
        }
        match (kind, why) {
            (SpaceKind::Try(block), Some((why, under))) => self.log_failure(block, why, under),
            (SpaceKind::Attempt, Some((why, under))) => {
                if let Some(block) = logged_under {
                    self.log_failure(block, why, under);
                }
            }
            (SpaceKind::Block(question), why) => {
                self.verdicts.push((question, answer));
                self.wake_block(self.block_key_of(question));
                if let Some((why, under)) = why {
                    let block = self.block_key_of(question);
                    self.log_failure(block, why, under);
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
        let restarted = self.add_space(
            name,
            around.expect("a round stands in a space"),
            SpaceKind::Round {
                question,
                key,
                assumed,
                start,
            },
        );
        self.space_mut(restarted).waiter = waiter;
        self.counts.rounds_again += 1;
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
    /// fixed refusal (Machine.v `drop`), or, opened in the order of the
    /// source, what it met as its world reads it (`failed_with`).
    pub(crate) fn fail(&mut self, space: SpaceId, why: Option<(Failure, Open)>) {
        let answer = self.failed_with(space, why.as_ref());
        self.end(space, why, answer);
    }

    /// What `space`, failing for `why`, is refused with: an attempt opened
    /// in the order of the source took its steps in one order, so what it
    /// met first is the first in the source in every order the engine runs
    /// in, and its world says what refusal that is (`Runs::failed`), read
    /// while the space and its holes live. Any other space gets the one
    /// fixed refusal, since what it met first follows the order. Machine.v
    /// has no attempt in the order of the source: there every failed
    /// attempt gets the fixed refusal.
    pub(crate) fn failed_with(&self, space: SpaceId, why: Option<&(Failure, Open)>) -> Answer {
        let Some((failure, under)) = why.filter(|_| self.in_order(space)) else {
            return Self::refused(Reason::Conflicted);
        };
        let described;
        let met = match *failure {
            Failure::Refused(refusal)
            | Failure::Unmet {
                given: Err(refusal),
                ..
            }
            | Failure::Unequal {
                refused: refusal, ..
            } => Met::Refused(refusal),
            Failure::Unmet { question, .. } => Met::Unmet(question),
            Failure::Stuck {
                described: hole, ..
            } => {
                described = hole;
                Met::Stuck(described.as_slice())
            }
            Failure::Cycle(hole, _) => Met::Cycle(self.description(hole)),
            Failure::Conflict(..) => Met::Clash,
        };
        Err(self.world.failed(met, &self.met_under(space, *under)))
    }

    /// What `space`, refused as stuck, is refused with: an attempt opened in
    /// the order of the source, with every hole its tasks waited on,
    /// `waited`, the task at the earliest place first, for its world to say
    /// which the refusal names; any other space, the one fixed refusal.
    pub(crate) fn stuck_with(&self, space: SpaceId, waited: &[(Key, Failure, Open)]) -> Answer {
        if !self.in_order(space) {
            return Self::refused(Reason::Conflicted);
        }
        let mut holes: Vec<ValueId> = Vec::new();
        for (_, failure, _) in waited {
            if let Failure::Stuck {
                described: Some(hole),
                ..
            } = failure
                && !holes.contains(hole)
            {
                holes.push(*hole);
            }
        }
        let under = waited.first().map_or(Open::NONE, |(_, _, under)| *under);
        Err(self
            .world
            .failed(Met::Stuck(&holes), &self.met_under(space, under)))
    }

    /// Whether `space` is an attempt opened in the order of the source.
    fn in_order(&self, space: SpaceId) -> bool {
        matches!(self.space(space).kind, SpaceKind::Attempt) && self.opened_in_order(space)
    }

    /// The questions and actions what `space` met was met under, `open`,
    /// innermost first; what no task met, as a join refused where a space
    /// was kept, is met under what the attempt's waiter is under.
    fn met_under(&self, space: SpaceId, open: Open) -> Vec<luminus_rules::Asked> {
        let asked = |open: Open| -> Vec<luminus_rules::Asked> {
            self.names
                .asked_under(open)
                .map(|key| self.names.key_name(key).question)
                .collect()
        };
        let mut under = asked(open);
        if under.is_empty()
            && let Some(waiter) = self.space(space).waiter
        {
            under = asked(self.task(waiter).context.open);
        }
        under
    }

    /// A conflict, met in `space` by a task with the questions `under`
    /// open around it: the attempt it is in fails (Machine.v `conflict`).
    pub(crate) fn conflict(&mut self, space: SpaceId, why: Failure, under: Open) {
        let attempt = self.attempt_of(space);
        self.fail(attempt, Some((why, under)));
    }

    /// A space committed: its layer joined into the space around, a
    /// block's facts fact by fact, then each hole it binds that the view
    /// around leaves unbound; its holes and what is still inside it go
    /// there (Machine.v `keep`, `join_into`). Where a join refuses, the
    /// space around fails. A hole the view around binds already, the space
    /// has equated with it by then: the binding around came after, and made
    /// the task that equated the two in the space.
    pub(crate) fn keep(&mut self, space: SpaceId, value: ValueId) {
        let around = self.space(space).around.expect("Root never commits");
        let entries = self.space(space).layer.entries();
        for (fact, told) in entries.iter().copied() {
            if !matches!(fact, crate::Fact::Made(_)) && !self.told_in(around, fact, told) {
                return self.conflict(around, Failure::Conflict(fact, told), Open::NONE);
            }
        }
        for (fact, told) in entries {
            if let crate::Fact::Made(hole) = fact
                && self.binding_seen(around, hole).is_none()
            {
                let teller = crate::holes::Teller {
                    open: None,
                    place: self.space(space).name,
                };
                self.bound_in(around, hole, told, Some(space), teller);
            }
        }
        self.uncount_script(space);
        let posters = std::mem::take(&mut self.space_mut(space).posters);
        self.space_mut(around).posters.extend(posters);
        let made = std::mem::take(&mut self.space_mut(space).made);
        let made_as = std::mem::take(&mut self.space_mut(space).made_as);
        for cell in &made {
            if let Some(makers) = self.makers.get_mut(cell) {
                makers.retain(|maker| *maker != space);
            }
            self.made_out(around, *cell, made_as[cell]);
        }
        for cell in made {
            self.wake(crate::Fact::Made(cell));
        }
        // What is inside the space is inside the space around: the tasks
        // directly in it stand there, and every waiter that stood in it.
        let inside = self.tasks_within(space);
        for id in self.members_of(space) {
            self.task_mut(id).space = around;
            self.enlist(id);
        }
        for id in inside.iter().copied() {
            let task = self.task_mut(id);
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
        // What the space posted joins the space around: a hole settled
        // around may move.
        self.note_settled_written();
        // A round kept shows what was told inside it of a fact made outside
        // it: a fact a space froze may move without a tell.
        if matches!(self.space(space).kind, SpaceKind::Round { .. }) {
            for inner in self.subtree(space) {
                for (fact, _) in self.space(inner).layer.entries() {
                    self.note_written(fact);
                }
            }
        }
        let inner_spaces = self.children_of(space);
        for inner in inner_spaces.iter().copied() {
            self.move_space(inner, around);
        }
        self.name_around_instead(space, inner_spaces.clone(), around);
        let choices = std::mem::take(&mut self.space_mut(space).choices);
        self.space_mut(around).choices.extend(choices);
        self.touch_space(space);
        self.unindex_space(space);
        let committed = self.spaces.remove(space).expect("a live space");
        for id in inside {
            self.recount_anew(id);
        }
        for inner in inner_spaces {
            self.recount_scripts_within(inner);
        }
        // A kept trial's copies go to the trial around it.
        if matches!(committed.kind, SpaceKind::Trial) {
            self.keep_trail(space);
        }
        self.wake_answering();
        let at = matches!(committed.kind, SpaceKind::Attempt | SpaceKind::Try(_))
            .then_some(committed.ended_at);
        if let Some(waiter) = committed.waiter {
            self.resume_waiter(waiter, space, Ok(value), at);
        }
    }
}
