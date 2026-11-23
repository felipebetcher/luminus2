//! How a trial gives its frame back: a trail, as the WAM keeps one
//! (Warren, "An abstract Prolog instruction set", 1983), in place of the
//! copy Machine.v sets aside.
//!
//! A trial opens in a settled frame, and Machine.v's stability says that
//! nothing outside the frame writes inside it until the trial ends. So the
//! trial copies nothing when it opens: it notes how many tasks and spaces
//! had been made, the frame's choices, and the trials open in the frame.
//! A task or a space made before it is copied where it is first written
//! inside it (`touch_task`, `touch_space`, called by every write: the
//! step of a task, `task_mut`, `space_mut`, a removal), into the trail of
//! the innermost trial it stands in that needs it.
//!
//! Where the trial fails, what was made in it goes, what it touched comes
//! back from its copy, and what it never touched only moves from the trial
//! back to the frame: the frame is as it was. Where it is kept, the copies
//! it holds go to the trail of the trial around it, which needs those of
//! what was there when it opened and not yet copied.
//!
//! The spaces inside a failed trial are made anew (`born`), so no answer
//! kept while it ran, read through one of them, is taken again.
//!
//! Time: O(1) to open a trial, but its moving what is directly in the
//! frame into it; O(the task or space) for its first write in a trial;
//! O(what is inside the trial) where it fails, and O(its copies) where it
//! is kept.

use luminus_rules::Runs;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use luminus_rules::Rules;
use luminus_structures::Set;

use crate::spaces::Space;
use crate::task::{ChoiceKey, Opening, State, Task};
use crate::{Machine, SpaceId, TaskId};

pub struct Trail {
    trial: SpaceId,
    frame: SpaceId,
    opener: TaskId,
    /// Tasks and spaces made up to these counts were there when it opened.
    tasks_before: u64,
    spaces_before: u64,
    tasks: Vec<(TaskId, Task)>,
    touched_tasks: Set<TaskId>,
    spaces: Vec<(SpaceId, Space)>,
    touched_spaces: Set<SpaceId>,
    /// The frame's choices, and the trials open inside the frame, as they
    /// were.
    choices: BinaryHeap<Reverse<ChoiceKey>>,
    trails: Vec<Trail>,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// The trials `space` stands in, the innermost first: a walk of the
    /// trials around, by the nearest each names.
    fn trails_around(&self, space: SpaceId) -> Vec<SpaceId> {
        let mut found = Vec::new();
        let mut at = self.trial_around(space);
        while let Some(trial) = at {
            if self.trails.contains_key(&trial) {
                found.push(trial);
            }
            at = self.space(trial).nearest.trial;
        }
        found
    }

    /// Before a task is first written in a trial, its copy is kept.
    #[inline]
    pub(crate) fn touch_task(&mut self, id: TaskId) {
        if !self.trails.is_empty() {
            self.touch_task_in_trial(id);
        }
    }

    fn touch_task_in_trial(&mut self, id: TaskId) {
        let Some(task) = self.tasks.get(id) else {
            return;
        };
        let (space, born) = (task.space, task.born);
        for at in self.trails_around(space) {
            let trail = &self.trails[&at];
            if trail.opener == id {
                // The opener goes on from the frame as it opened the trial.
                continue;
            }
            if born > trail.tasks_before || trail.touched_tasks.contains(&id) {
                return;
            }
            self.unkeep_runs(id);
            let copy = self.copy_task(id);
            let trail = self.trails.get_mut(&at).expect("an open trial's trail");
            trail.touched_tasks.insert(id);
            trail.tasks.push((id, copy));
            return;
        }
    }

    /// Before a space is first written in a trial, its copy is kept.
    #[inline]
    pub(crate) fn touch_space(&mut self, id: SpaceId) {
        if !self.trails.is_empty() {
            self.touch_space_in_trial(id);
        }
    }

    fn touch_space_in_trial(&mut self, id: SpaceId) {
        let Some(space) = self.spaces.get(id) else {
            return;
        };
        let born = space.born;
        let Some(&at) = self.trails_around(id).first() else {
            return;
        };
        let trail = &self.trails[&at];
        if trail.trial == id || born > trail.spaces_before || trail.touched_spaces.contains(&id) {
            return;
        }
        let copy = self.space(id).clone();
        let trail = self.trails.get_mut(&at).expect("an open trial's trail");
        trail.touched_spaces.insert(id);
        trail.spaces.push((id, copy));
    }

    /// A trial opens in `frame`, for `opener`: its trail notes what is
    /// there, and nothing is copied. Called once the trial's space is made
    /// and what was in the frame moved into it.
    pub(crate) fn begin_trail(
        &mut self,
        trial: SpaceId,
        frame: SpaceId,
        opener: TaskId,
        tasks_before: u64,
        spaces_before: u64,
        choices: BinaryHeap<Reverse<ChoiceKey>>,
    ) {
        let inside: Vec<SpaceId> = self
            .trails
            .keys()
            .copied()
            .filter(|open| self.strictly(*open, frame))
            .collect();
        let trails = inside.into_iter().map(|at| self.copy_trail(at)).collect();
        self.trails.insert(
            trial,
            Trail {
                trial,
                frame,
                opener,
                tasks_before,
                spaces_before,
                tasks: Vec::new(),
                touched_tasks: Set::new(),
                spaces: Vec::new(),
                touched_spaces: Set::new(),
                choices,
                trails,
            },
        );
    }

    /// A copy of the trail of the trial `at`, its copies copied.
    fn copy_trail(&mut self, at: SpaceId) -> Trail {
        let trail = std::mem::replace(
            self.trails.get_mut(&at).expect("an open trial's trail"),
            Self::empty_trail(),
        );
        let copy = self.duplicate(&trail);
        *self.trails.get_mut(&at).expect("an open trial's trail") = trail;
        copy
    }

    fn empty_trail() -> Trail {
        Trail {
            trial: luminus_structures::Id::from_index(0),
            frame: luminus_structures::Id::from_index(0),
            opener: luminus_structures::Id::from_index(0),
            tasks_before: 0,
            spaces_before: 0,
            tasks: Vec::new(),
            touched_tasks: Set::new(),
            spaces: Vec::new(),
            touched_spaces: Set::new(),
            choices: BinaryHeap::new(),
            trails: Vec::new(),
        }
    }

    /// A trail copied with the trails inside it, in a loop: trials nest as
    /// deep as choices open one inside another.
    fn duplicate(&mut self, trail: &Trail) -> Trail {
        // Every trail of the tree, each after the one it is inside.
        let mut order: Vec<(&Trail, Option<usize>)> = vec![(trail, None)];
        let mut at = 0;
        while at < order.len() {
            let inside = order[at].0;
            order.extend(inside.trails.iter().map(|inner| (inner, Some(at))));
            at += 1;
        }
        let mut copies: Vec<Option<Trail>> = order
            .iter()
            .map(|(trail, _)| Some(self.duplicate_alone(trail)))
            .collect();
        // Each copy into the one it is inside, the last first: its own
        // inner copies are in it by then, in reverse, and are turned.
        for at in (1..order.len()).rev() {
            let mut copy = copies[at].take().expect("each copy is taken once");
            copy.trails.reverse();
            let around = order[at].1.expect("only the first trail is inside none");
            copies[around]
                .as_mut()
                .expect("a trail is taken after those inside it")
                .trails
                .push(copy);
        }
        let mut copy = copies[0].take().expect("the first trail");
        copy.trails.reverse();
        copy
    }

    /// One trail copied, its inner trails left out.
    fn duplicate_alone(&mut self, trail: &Trail) -> Trail {
        let mut touched_tasks = Set::new();
        let mut tasks = Vec::new();
        for (id, task) in &trail.tasks {
            touched_tasks.insert(*id);
            let copy = self.deepen(task.shallow());
            tasks.push((*id, copy));
        }
        let mut touched_spaces = Set::new();
        for (id, _) in &trail.spaces {
            touched_spaces.insert(*id);
        }
        Trail {
            trial: trail.trial,
            frame: trail.frame,
            opener: trail.opener,
            tasks_before: trail.tasks_before,
            spaces_before: trail.spaces_before,
            tasks,
            touched_tasks,
            spaces: trail
                .spaces
                .iter()
                .map(|(id, space)| (*id, space.clone()))
                .collect(),
            touched_spaces,
            choices: trail.choices.clone(),
            trails: Vec::new(),
        }
    }

    /// A trial failed: its frame gets back what it held when the trial
    /// opened. The trial's waiter is left waiting, for `end` to resume.
    pub(crate) fn fail_trial(&mut self, trial: SpaceId) {
        let trail = self.trails.remove(&trial).expect("a trial has a trail");
        let region = self.subtree(trial);
        for id in &region {
            self.uncount_script(*id);
        }
        let tasks = self.tasks_within(trial);
        // The trials opened inside it end with it.
        let inner: Vec<Trail> = self.take_trails(|inner| region.contains(&inner));
        for inner in inner {
            self.forget_trail(inner);
        }
        let frame = trail.frame;
        let mut kept = Vec::new();
        for id in tasks {
            let born = self.task(id).born;
            if id == trail.opener {
                self.leave_waiting(id, trial);
            } else if born > trail.tasks_before {
                self.remove_task(id);
            } else if trail.touched_tasks.contains(&id) {
                self.uncount(id);
                self.unqueue(id);
                let live = self.tasks.remove(id).expect("a live task");
                self.drop_frames(live);
            } else {
                kept.push(id);
            }
        }
        // The trial itself goes once what it held has moved back: a space
        // that moves finds the trials around it through it.
        for id in &region {
            let space = self.space(*id);
            if *id != trial
                && (space.born > trail.spaces_before || trail.touched_spaces.contains(id))
            {
                self.unindex_space(*id);
                self.spaces.remove(*id);
            }
        }
        // What it touched comes back from its copy.
        let mut restored = Vec::new();
        for (id, mut space) in trail.spaces {
            restored.push(id);
            if space.around == Some(trial) {
                space.around = Some(frame);
            }
            space.active = 0;
            let around = space.around;
            self.spaces.restore(id, space);
            self.index_space(id);
            if let Some(around) = around {
                self.space_mut(around).children.push(id);
            }
        }
        for (id, mut task) in trail.tasks {
            task.counted = Vec::new();
            task.counted_for = None;
            // It comes back off the queue, and is put on it below.
            task.queued = false;
            Self::home(&mut task, trial, frame);
            self.tasks.restore(id, task);
            kept.push(id);
        }
        // What it never touched moves back to the frame.
        let spaces: Vec<SpaceId> = region
            .iter()
            .copied()
            .filter(|id| *id != trial && self.spaces.get(*id).is_some())
            .collect();
        for id in &spaces {
            if self.space(*id).around == Some(trial) {
                self.move_space(*id, frame);
            }
        }
        // What named the trial as its nearest names the frame's: what it
        // never touched, and what came back from a copy.
        let back: Vec<SpaceId> = spaces
            .iter()
            .chain(restored.iter())
            .copied()
            .filter(|id| {
                self.spaces
                    .get(*id)
                    .is_some_and(|space| space.around == Some(frame))
            })
            .collect();
        self.name_around_instead(trial, back, frame);
        self.unindex_space(trial);
        self.spaces.remove(trial);
        // No answer kept while the trial ran, read through a space of it,
        // is taken again: each is made anew.
        for id in spaces {
            self.born += 1;
            let born = self.born;
            if let Some(space) = self.spaces.get_mut(id) {
                space.born = born;
                space.active = 0;
            }
            self.mark_stable(id);
        }
        self.space_mut(frame).choices = trail.choices;
        for inner in trail.trails {
            self.trails.insert(inner.trial, inner);
        }
        // The scripts of what came back are counted anew: what a copy
        // counted was uncounted with the space it was copied from.
        for id in self.subtree(frame).into_iter().skip(1) {
            if let Some(space) = self.spaces.get_mut(id) {
                space.script_counted = Vec::new();
            }
            self.recount_script(id);
        }
        for id in kept {
            if let Some(task) = self.tasks.get_mut(id) {
                Self::home(task, trial, frame);
                task.counted = Vec::new();
                task.counted_for = None;
            }
            self.enlist(id);
            self.recount(id);
            self.ready(id);
        }
        self.wake_answering();
    }

    /// A task that stood in the trial stands in its frame.
    fn home(task: &mut Task, trial: SpaceId, frame: SpaceId) {
        if task.space == trial {
            task.space = frame;
        }
        for opening in &mut task.openings {
            if let Opening::Attempt { around, .. } = opening
                && *around == trial
            {
                *around = frame;
            }
        }
    }

    /// The task that opened `space` stays as its waiter; what it ran inside
    /// goes.
    pub(crate) fn leave_waiting(&mut self, id: TaskId, space: SpaceId) {
        self.touch_task(id);
        let Some(index) = self.task(id).openings.iter().position(
            |opening| matches!(opening, Opening::Attempt { space: opened, .. } if *opened == space),
        ) else {
            return;
        };
        let task = self.tasks.get_mut(id).expect("a live task");
        let dropped: Vec<Opening> = task.openings.drain(index + 1..).collect();
        let Opening::Attempt { caller, around, .. } = task.openings[index] else {
            unreachable!()
        };
        let frames: Vec<_> = task
            .frames
            .drain(caller + 1..)
            .map(|frame| frame.rule)
            .collect();
        task.state = State::Waiting(space);
        task.space = around;
        for frame in frames {
            self.rules.remove(&mut self.frames, frame);
        }
        for opening in dropped {
            if let Opening::Attempt { snapshot, .. } = opening {
                self.rules.remove(&mut self.frames, snapshot);
            }
        }
        self.enlist(id);
    }

    /// A trial kept: the copies it holds of what was there when the trial
    /// around it opened, and that trial has not copied, go to that trial.
    pub(crate) fn keep_trail(&mut self, trial: SpaceId) {
        let Some(trail) = self.trails.remove(&trial) else {
            return;
        };
        let outer = self.trails_around(trail.frame).first().copied();
        for (id, task) in trail.tasks {
            match outer {
                Some(outer)
                    if self.trails[&outer].opener != id
                        && task.born <= self.trails[&outer].tasks_before
                        && !self.trails[&outer].touched_tasks.contains(&id) =>
                {
                    let outer = self.trails.get_mut(&outer).expect("an open trial's trail");
                    outer.touched_tasks.insert(id);
                    outer.tasks.push((id, task));
                }
                _ => self.drop_frames(task),
            }
        }
        for (id, space) in trail.spaces {
            if let Some(outer) = outer
                && space.born <= self.trails[&outer].spaces_before
                && !self.trails[&outer].touched_spaces.contains(&id)
            {
                let outer = self.trails.get_mut(&outer).expect("an open trial's trail");
                outer.touched_spaces.insert(id);
                outer.spaces.push((id, space));
            }
        }
        for inner in trail.trails {
            self.forget_trail(inner);
        }
    }

    /// The trails of the trials inside `space`, which is cleared: their
    /// copies go.
    pub(crate) fn forget_trails_inside(&mut self, inside: &[SpaceId]) {
        let gone: Vec<Trail> = self.take_trails(|trial| inside.contains(&trial));
        for trail in gone {
            self.forget_trail(trail);
        }
    }

    /// The trails of the trials `chosen` takes, taken out.
    fn take_trails(&mut self, chosen: impl Fn(SpaceId) -> bool) -> Vec<Trail> {
        let trials: Vec<SpaceId> = self
            .trails
            .keys()
            .copied()
            .filter(|trial| chosen(*trial))
            .collect();
        trials
            .into_iter()
            .filter_map(|trial| self.trails.remove(&trial))
            .collect()
    }

    /// A trail and the trails inside it dropped, in a loop.
    fn forget_trail(&mut self, trail: Trail) {
        let mut pending = vec![trail];
        while let Some(trail) = pending.pop() {
            for (_, task) in trail.tasks {
                self.drop_frames(task);
            }
            pending.extend(trail.trails);
        }
    }

    pub(crate) fn copy_task(&mut self, id: TaskId) -> Task {
        let task = self.task(id).shallow();
        self.deepen(task)
    }

    /// A shallow copy's frames copied.
    pub(crate) fn deepen(&mut self, mut task: Task) -> Task {
        for frame in &mut task.frames {
            frame.rule = self.rules.copy(&mut self.frames, frame.rule);
        }
        for opening in &mut task.openings {
            if let Opening::Attempt { snapshot, .. } = opening {
                *snapshot = self.rules.copy(&mut self.frames, *snapshot);
            }
        }
        task
    }

    pub(crate) fn drop_frames(&mut self, task: Task) {
        for frame in task.frames {
            self.rules.remove(&mut self.frames, frame.rule);
        }
        for opening in task.openings {
            if let Opening::Attempt { snapshot, .. } = opening {
                self.rules.remove(&mut self.frames, snapshot);
            }
        }
    }
}
