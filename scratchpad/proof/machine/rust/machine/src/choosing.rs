//! Stability, and the step a settled space takes (Machine.v "stability"
//! and `group_step`).
//!
//! A space is stable where nothing inside it can step and every task
//! blocked inside it waits on a fact made inside its frame, on a fact of a
//! block that has left, or on a cell no step can tell. It settles where it
//! is stable and no space inside it is, but a round that defers; only then
//! it takes a step of its own: it opens the trial a task of it waits to
//! open, gives its body's refusal, keeps a trial, starts a round again,
//! chooses its least choice, commits, or refuses one stuck space.
//!
//! A trial takes what is inside its frame and sets a copy aside, as
//! Machine.v does: where it fails, the frame gets the copy back.
//!
//! Time, for now as Machine.v: O(every task and space) to tell whether a
//! space is stable, and O(what is inside the frame) to open a trial.

use rules::{Rules, Stage};

use crate::names::Context;
use crate::spaces::{Failure, Space, SpaceKind};
use crate::task::{Opening, State, Task, Wait};
use crate::{Machine, SpaceId, TaskId};

/// What a frame held inside when a trial opened in it, copied.
pub struct Saved {
    frame: SpaceId,
    tasks: Vec<(TaskId, Task)>,
    spaces: Vec<(SpaceId, Space)>,
    choices: std::collections::BinaryHeap<std::cmp::Reverse<crate::task::ChoiceKey>>,
    asides: Vec<(SpaceId, Saved)>,
}

impl<R: Rules> Machine<R> {
    /// Nothing inside `space` can step, and every task blocked inside it
    /// waits on what nothing outside `home` can tell, or to open a trial.
    fn stable_in(&self, space: SpaceId, home: SpaceId) -> bool {
        self.tasks_within(space).into_iter().all(|id| {
            if matches!(self.task(id).state, State::Waiting(_)) {
                return true;
            }
            match self.waits(id) {
                None => false,
                Some(Wait::Answering | Wait::Waiter | Wait::Opener) => true,
                Some(Wait::Fact(fact)) => {
                    self.untold(fact) || self.made_inside(home, fact) || self.has_left(fact)
                }
            }
        })
    }

    /// The spaces the task is active in, from its own out: all of them
    /// where it can step; where it waits on a fact, those whose frame does
    /// not hold the fact's maker, which are the innermost ones; none where
    /// it waits on nothing outside, or waits for an attempt or a trial.
    fn active_in(&self, id: TaskId) -> Vec<SpaceId> {
        let task = self.task(id);
        if matches!(task.state, State::Waiting(_)) {
            return Vec::new();
        }
        match self.waits(id) {
            None => self.chain(task.space),
            Some(Wait::Fact(fact)) if !self.untold(fact) && !self.has_left(fact) => self
                .chain(task.space)
                .into_iter()
                .take_while(|space| !self.made_inside(self.frame_of(*space), fact))
                .collect(),
            Some(_) => Vec::new(),
        }
    }

    /// The task counted again in the spaces it is active in, where its
    /// space or what it waits on changed since it was last counted.
    pub(crate) fn recount(&mut self, id: TaskId) {
        let Some(task) = self.tasks.get(id) else {
            return;
        };
        let now = if matches!(task.state, State::Waiting(_)) {
            (task.space, Some(Wait::Waiter))
        } else {
            (task.space, self.waits(id))
        };
        if task.counted_for == Some(now) {
            return;
        }
        self.uncount(id);
        let active: Vec<(SpaceId, u64)> = self
            .active_in(id)
            .into_iter()
            .map(|space| (space, self.space(space).born))
            .collect();
        for (space, _) in &active {
            self.space_mut(*space).active += 1;
        }
        let task = self.task_mut(id);
        task.counted = active;
        task.counted_for = Some(now);
    }

    /// The task counted again whatever it was counted for: the spaces
    /// around it, or what made its fact, changed.
    pub(crate) fn recount_anew(&mut self, id: TaskId) {
        if let Some(task) = self.tasks.get_mut(id) {
            task.counted_for = None;
        }
        self.recount(id);
    }

    /// The task counted in no space; a space gone, or made again at its
    /// handle, is passed over.
    pub(crate) fn uncount(&mut self, id: TaskId) {
        let counted = std::mem::take(&mut self.task_mut(id).counted);
        for (space, born) in counted {
            if let Some(counted) = self.spaces.get_mut(space)
                && counted.born == born
            {
                counted.active -= 1;
                if counted.active == 0 {
                    self.stable_spaces.push(space);
                }
            }
        }
    }

    /// Stable against its frame: nothing outside the frame can move it. It
    /// is read off the count of active tasks.
    pub(crate) fn stable(&self, space: SpaceId) -> bool {
        self.space(space).active == 0
    }

    /// Machine.v's `stable`, by a scan of every task: what the audit holds
    /// the count to.
    pub(crate) fn stable_by_scan(&self, space: SpaceId) -> bool {
        self.stable_in(space, self.frame_of(space))
    }

    /// Stable against itself: no fact of the frame around can wake it.
    fn stable_alone(&self, space: SpaceId) -> bool {
        self.stable_in(space, space)
    }

    /// A round that cannot take its step yet: its rule has not answered, or
    /// its answer throws its work away while a fact of its frame could
    /// still wake that work.
    fn deferring(&self, space: SpaceId) -> bool {
        match (self.space(space).kind, self.space(space).answer) {
            (SpaceKind::Round { .. }, None) => true,
            (SpaceKind::Round { .. }, Some(_)) => {
                self.throws(space)
                    && !(self.stable_alone(space)
                        && self
                            .subtree(space)
                            .into_iter()
                            .skip(1)
                            .all(|inner| !self.stable(inner)))
            }
            _ => false,
        }
    }

    /// Stable, with no stable space inside it but a round that defers;
    /// `stable` are the stable spaces.
    fn settled(&self, space: SpaceId, stable: &[SpaceId]) -> bool {
        self.stable(space)
            && stable
                .iter()
                .all(|inner| !self.strictly(*inner, space) || self.deferring(*inner))
    }

    /// The spaces a stuck `space` may refuse: those inside it with nothing
    /// open inside, a trial counted whole; or `space` itself, and a trial
    /// always itself.
    fn stuck_inside(&self, space: SpaceId) -> Vec<SpaceId> {
        if self.through(space) {
            return vec![space];
        }
        let inner: Vec<SpaceId> = self.subtree(space).into_iter().skip(1).collect();
        let hidden = |candidate: SpaceId| {
            inner
                .iter()
                .any(|other| self.through(*other) && self.strictly(candidate, *other))
        };
        let leaf =
            |candidate: SpaceId| self.through(candidate) || self.children_of(candidate).is_empty();
        let stuck: Vec<SpaceId> = inner
            .iter()
            .copied()
            .filter(|candidate| leaf(*candidate) && !hidden(*candidate))
            .collect();
        if stuck.is_empty() { vec![space] } else { stuck }
    }

    /// What the tasks of a space refused as stuck waited on, by the block
    /// each works for; a block's question that has answered works for no
    /// question open, and is not logged.
    fn waited(&self, space: SpaceId) -> Vec<(crate::Key, Failure)> {
        self.tasks_within(space)
            .into_iter()
            .filter(|id| !matches!(self.task(*id).state, State::Waiting(_)))
            .filter_map(|id| {
                let block = self.names.outermost(self.task(id).context.open)?;
                let fact = match self.waits(id) {
                    Some(Wait::Fact(fact)) => Some(fact),
                    _ => None,
                };
                Some((block, Failure::Stuck(fact)))
            })
            .collect()
    }

    /// The step of a settled space; false where it has none.
    pub(crate) fn step_space(&mut self, space: SpaceId, stable: &[SpaceId]) -> bool {
        if !self.settled(space, stable) || self.deferring(space) {
            return false;
        }
        if let Some(opener) = self.least_opener(space) {
            self.open_trial(opener);
            return true;
        }
        let blocked = self
            .tasks_within(space)
            .into_iter()
            .any(|id| !matches!(self.task(id).state, State::Waiting(_)));
        let open = !self.children_of(space).is_empty();
        let (answer, kind) = (self.space(space).answer, self.space(space).kind);
        match (answer, kind) {
            (Some(Err(refusal)), _) => {
                self.end(space, Some(Failure::Refused(refusal)), Err(refusal))
            }
            (Some(Ok(value)), SpaceKind::Trial) => self.keep(space, value),
            (
                Some(Ok(value)),
                SpaceKind::Round {
                    question, assumed, ..
                },
            ) => match self.rules.join(question, assumed, value) {
                Some(joined) => self.restart_round(space, joined),
                None => self.end(space, None, Self::refused(rules::Reason::AsksItself)),
            },
            (_, SpaceKind::Round { .. }) => return false,
            (_, SpaceKind::Trial) | (None, SpaceKind::Block(_)) => {
                if !self.choose(space) {
                    self.refuse_stuck(space);
                }
            }
            (Some(Ok(value)), _) => {
                if !self.choose(space) {
                    if !blocked && !open {
                        self.keep(space, value)
                    } else {
                        self.refuse_stuck(space)
                    }
                }
            }
            _ => self.refuse_stuck(space),
        }
        true
    }

    /// The least task of the attempt waiting to open a trial: the earliest
    /// place, then the earliest space.
    fn least_opener(&self, space: SpaceId) -> Option<TaskId> {
        self.tasks_within(space)
            .into_iter()
            .filter(|id| {
                self.attempt_of(self.task(*id).space) == space
                    && self.waits(*id) == Some(Wait::Opener)
            })
            .reduce(|least, other| {
                let (a, b) = (self.task(other), self.task(least));
                let earlier = self.names.earlier(a.context.place, b.context.place)
                    || (a.context.place == b.context.place
                        && self
                            .names
                            .earlier(self.space(a.space).name, self.space(b.space).name));
                if earlier { other } else { least }
            })
    }

    /// The attempt chooses its least choice: the least stage, then the
    /// earliest place in the text. Its choices are its own and those of
    /// the rounds in it. False where it has none.
    fn choose(&mut self, space: SpaceId) -> bool {
        let mut holders = vec![space];
        let mut at = 0;
        while at < holders.len() {
            for child in self.children_of(holders[at]) {
                if matches!(self.space(child).kind, SpaceKind::Round { .. }) {
                    holders.push(child);
                }
            }
            at += 1;
        }
        let Some(holder) = holders
            .into_iter()
            .filter(|holder| !self.space(*holder).choices.is_empty())
            .min_by(|a, b| {
                self.space(*a)
                    .choices
                    .peek()
                    .cmp(&self.space(*b).choices.peek())
                    .reverse()
            })
        else {
            return false;
        };
        let std::cmp::Reverse(key) = self
            .space_mut(holder)
            .choices
            .pop()
            .expect("a choice is there");
        let mut task = self
            .choices
            .get(&key.number)
            .expect("the task of a choice")
            .shallow();
        task.space = holder;
        let task = self.add_task(task);
        self.ready(task);
        true
    }

    /// A requirement of a later stage made in `space`: a choice.
    pub(crate) fn add_choice(&mut self, space: SpaceId, stage: Stage, task: Task) {
        self.choices_made += 1;
        let number = self.choices_made;
        let mut place = self.names.steps(task.context.place);
        place.reverse();
        self.choices.insert(number, task);
        self.space_mut(space)
            .choices
            .push(std::cmp::Reverse(crate::task::ChoiceKey {
                stage,
                place,
                number,
            }));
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

    // ------------------------------------------------------------ trials

    /// A task of a later stage at an attempt opens a trial, as a step of
    /// its settled frame: the trial takes what is inside the frame, and a
    /// copy is set aside (Machine.v `attempted`, `Trial`).
    fn open_trial(&mut self, opener: TaskId) {
        self.note(opener, crate::memory::Event::Unkept);
        let frame = self.task(opener).space;
        let saved = self.save(frame, Some(opener));
        let context: Context = self.task(opener).context;
        let name = self.names.advance(context.place);
        let trial = self.add_space(Space::new(name, Some(frame), SpaceKind::Trial));
        // What was inside the frame is inside the trial.
        let inside: Vec<TaskId> = self
            .tasks_within(frame)
            .into_iter()
            .filter(|id| *id != opener)
            .collect();
        for id in self.members_of(frame) {
            if id != opener {
                self.task_mut(id).space = trial;
                self.enlist(id);
            }
        }
        for id in inside.iter().copied() {
            let task = self.task_mut(id);
            for opening in &mut task.openings {
                if let Opening::Attempt { around, .. } = opening
                    && *around == frame
                {
                    *around = trial;
                }
            }
        }
        for inner in self.children_of(frame) {
            if inner != trial {
                self.move_space(inner, trial);
            }
        }
        let choices = std::mem::take(&mut self.space_mut(frame).choices);
        self.space_mut(trial).choices.extend(choices);
        self.asides.push((trial, saved));
        for id in inside {
            self.recount_anew(id);
        }
        // The opener's body runs in the trial, under it; the opener waits.
        let caller = self.task(opener).frames.len() - 1;
        let live = self.task(opener).frames[caller].rule;
        let snapshot = self.rules.copy(&mut self.frames, live);
        let waiter_place = self.names.advance(name);
        let body_place = self.names.enter(name);
        self.space_mut(trial).waiter = Some(opener);
        let task = self.task_mut(opener);
        task.openings.push(Opening::Attempt {
            space: trial,
            snapshot,
            waiter: Context {
                place: waiter_place,
                ..context
            },
            around: frame,
            caller,
        });
        task.context.place = body_place;
        task.space = trial;
        task.state = State::Resume(rules::Reply::Run);
        self.enlist(opener);
        self.ready(opener);
    }

    /// A copy of what is inside `frame`, but `leaving`.
    fn save(&mut self, frame: SpaceId, leaving: Option<TaskId>) -> Saved {
        let tasks: Vec<TaskId> = self
            .tasks_within(frame)
            .into_iter()
            .filter(|id| Some(*id) != leaving)
            .collect();
        let tasks = tasks
            .into_iter()
            .map(|id| (id, self.copy_task(id)))
            .collect();
        let spaces: Vec<SpaceId> = self.subtree(frame).into_iter().skip(1).collect();
        let spaces = spaces
            .into_iter()
            .map(|id| (id, self.space(id).clone()))
            .collect();
        let choices = self.space(frame).choices.clone();
        let asides: Vec<usize> = (0..self.asides.len())
            .filter(|at| self.strictly(self.asides[*at].0, frame))
            .collect();
        let asides = asides
            .into_iter()
            .map(|at| (self.asides[at].0, self.copy_saved(at)))
            .collect();
        Saved {
            frame,
            tasks,
            spaces,
            choices,
            asides,
        }
    }

    fn copy_saved(&mut self, at: usize) -> Saved {
        let saved_frame = self.asides[at].1.frame;
        let saved = std::mem::replace(
            &mut self.asides[at].1,
            Saved {
                tasks: Vec::new(),
                spaces: Vec::new(),
                frame: saved_frame,
                choices: std::collections::BinaryHeap::new(),
                asides: Vec::new(),
            },
        );
        let copy = self.copy_whole(&saved);
        self.asides[at].1 = saved;
        copy
    }

    fn copy_whole(&mut self, saved: &Saved) -> Saved {
        Saved {
            tasks: saved
                .tasks
                .iter()
                .map(|(id, task)| (*id, self.copy_of(task)))
                .collect(),
            spaces: saved
                .spaces
                .iter()
                .map(|(id, space)| (*id, space.clone()))
                .collect(),
            frame: saved.frame,
            choices: saved.choices.clone(),
            asides: saved
                .asides
                .iter()
                .map(|(id, inner)| (*id, self.copy_whole(inner)))
                .collect(),
        }
    }

    fn copy_task(&mut self, id: TaskId) -> Task {
        let task = self.task(id).shallow();
        self.deepen(task)
    }

    fn copy_of(&mut self, task: &Task) -> Task {
        self.deepen(task.shallow())
    }

    /// A shallow copy's frames copied.
    fn deepen(&mut self, mut task: Task) -> Task {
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

    /// A failed trial's frame gets back what was set aside: the frame is as
    /// it was.
    pub(crate) fn give_back(&mut self, saved: Saved) {
        for (id, mut space) in saved.spaces {
            space.active = 0;
            let around = space.around;
            self.spaces.restore(id, space);
            self.stable_spaces.push(id);
            self.index_space(id);
            if let Some(around) = around {
                self.space_mut(around).children.push(id);
            }
        }
        for (id, mut task) in saved.tasks {
            task.counted = Vec::new();
            task.counted_for = None;
            self.tasks.restore(id, task);
            self.enlist(id);
            self.recount(id);
            self.ready(id);
        }
        self.space_mut(saved.frame).choices = saved.choices;
        self.asides.extend(saved.asides);
    }

    /// What was set aside and will not be given back.
    pub(crate) fn forget(&mut self, saved: Saved) {
        for (_, task) in saved.tasks {
            self.drop_frames(task);
        }
        for (_, inner) in saved.asides {
            self.forget(inner);
        }
    }

    fn drop_frames(&mut self, task: Task) {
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
