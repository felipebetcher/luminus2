//! Stability, and the step a stable space takes (Machine.v "stability",
//! `own_step`, `barrier_step`, `group_step`).
//!
//! A space is stable where nothing inside it can step and nothing outside
//! its frame can still wake a task inside it: every blocked task waits on
//! a fact made inside its frame, on a fact of a block that has left, or on
//! a cell no step can tell; a task that goes on at any one of several
//! holes waits so on each. A stable space reads absence; every other step
//! is monotone. A space steps where it is stable and no space inside it
//! is stable with a step, so steps are taken innermost first. Its own
//! steps read only its own work: it opens the trial a task of it waits to
//! open, gives its body's refusal, keeps a trial, starts a round again, or
//! keeps itself. The rest are a barrier's (a block's try, its space where
//! it has none, or a trial), one decision at a time: the least choice
//! inside it runs; else every total its tasks wait to read is frozen
//! (`freezing.rs`); else the stuck space earliest in the text is refused.
//!
//! A trial takes what is inside its frame; how it gives it back where it
//! fails is its trail (`trail.rs`).
//!
//! Time, for now as Machine.v: O(every task and space) to tell whether a
//! space is stable, and O(the spaces inside a barrier) to find its least
//! choice.

use luminus_rules::Runs;
use luminus_rules::{Rules, Stage, ValueId};

use crate::names::Context;
use crate::spaces::{Failure, SpaceKind};
use crate::task::{Opening, State, Task, Wait};
use crate::{Machine, SpaceId, TaskId};

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// Nothing inside `space` can step, and every task blocked inside it
    /// waits on what nothing outside `home` can tell, or to open a trial.
    /// A space whose script waits counts as a task that waits on the holes
    /// it names, every one of which must be made inside `home`.
    fn stable_in(&self, space: SpaceId, home: SpaceId) -> bool {
        self.tasks_within(space).into_iter().all(|id| {
            if matches!(self.task(id).state, State::Waiting(_)) {
                return true;
            }
            match self.waits(id) {
                None => false,
                Some(Wait::Answering | Wait::Waiter | Wait::Opener) => true,
                Some(Wait::Fact(_)) => self.quiet_in(id, home),
            }
        }) && self.subtree(space).into_iter().all(|inner| {
            self.script_by_scan(inner)
                .into_iter()
                .all(|hole| self.made_inside(home, crate::Fact::Made(hole)))
        })
    }

    /// Whether nothing outside `home` can still wake the task, which waits
    /// on facts: one of them, or, where it goes on at any one (a read
    /// whether any of several holes is filled), every one, is one no step
    /// tells, of a block that has left, or made inside `home`. Else a tell
    /// outside wakes it, and a space around it is only suspended.
    fn quiet_in(&self, id: TaskId, home: SpaceId) -> bool {
        let unwritten = |fact: crate::Fact| {
            self.untold(fact) || self.has_left(fact) || self.made_inside(home, fact)
        };
        let facts = self.wait_facts(id);
        if self.wakes_on_any(id) {
            !facts.is_empty() && facts.into_iter().all(unwritten)
        } else {
            facts.into_iter().any(unwritten)
        }
    }

    /// Whether the task goes on once any one of the facts it waits on is
    /// told: a read whether any of several holes is filled (Machine.v
    /// `wakes_on_any`).
    fn wakes_on_any(&self, id: TaskId) -> bool {
        matches!(
            self.task(id).state,
            State::Perform(luminus_rules::Verb::Ask(luminus_rules::Asking::AnyFilled))
        )
    }

    /// The spaces the task is counted active in, from its own out: where
    /// it waits on a fact, those whose frame does not hold the fact's
    /// maker, which are the innermost ones; none otherwise.
    ///
    /// A task that can step is active in every space around it, and it is
    /// counted in none. The counts are read only to choose a space's own
    /// step, and a space steps only where no task can (`run`: the queue is
    /// empty, and the audit holds that every task that can step is on it).
    /// So the count of every space is right whenever it is read, and a task
    /// stepping into a deeper space counts nothing again: what is counted
    /// is what a wait spans.
    fn active_in(&self, id: TaskId) -> Vec<SpaceId> {
        let task = self.task(id);
        if matches!(task.state, State::Waiting(_)) {
            return Vec::new();
        }
        if self.wait_facts(id).is_empty() {
            return Vec::new();
        }
        let mut spaces = Vec::new();
        let mut at = Some(task.space);
        while let Some(space) = at
            && !self.quiet_in(id, self.frame_of(space))
        {
            spaces.push(space);
            at = self.space(space).around;
        }
        spaces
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
        self.list_whole_reader(id);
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
                    self.mark_stable(space);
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
    pub(crate) fn deferring(&self, space: SpaceId) -> bool {
        self.deferring_by(space, Self::stable)
    }

    /// `deferring`, with the stability of the spaces inside read by
    /// `stable`.
    fn deferring_by(&self, space: SpaceId, stable: fn(&Self, SpaceId) -> bool) -> bool {
        match (self.space(space).kind, self.space(space).answer) {
            (SpaceKind::Round { .. }, None) => true,
            (SpaceKind::Round { .. }, Some(_)) => {
                self.throws(space)
                    && !(self.stable_alone(space)
                        && self
                            .subtree(space)
                            .into_iter()
                            .skip(1)
                            .all(|inner| !stable(self, inner)))
            }
            _ => false,
        }
    }

    /// Machine.v's `stable`, read off the count while tasks are on the
    /// queue. Only a task on the queue can be counted for what it waited
    /// on before it was woken (`ready`, `recount`): every other task inside
    /// is counted for what it waits on now. So the count is taken without
    /// what each task on the queue inside was counted, and each of those
    /// is read as the scan reads it, which the audit holds equal to the
    /// scan. Time: O(the tasks on the queue).
    pub(crate) fn stable_beside_queue(&self, space: SpaceId) -> bool {
        let home = self.frame_of(space);
        let born = self.space(space).born;
        let mut stale = 0;
        for id in self.runnable.iter() {
            let Some(task) = self.tasks.get(*id) else {
                continue;
            };
            if !self.within(task.space, space) {
                continue;
            }
            if task.counted.contains(&(space, born)) {
                stale += 1;
            }
            let quiet = matches!(task.state, State::Waiting(_))
                || match self.waits(*id) {
                    None => false,
                    Some(Wait::Answering | Wait::Waiter | Wait::Opener) => true,
                    Some(Wait::Fact(_)) => self.quiet_in(*id, home),
                };
            if !quiet {
                return false;
            }
        }
        self.space(space).active == stale
    }

    /// Whether `space` may take a step while tasks are on the queue:
    /// stable, with a step, and no space inside it stable with one
    /// (Machine.v `settled`).
    pub(crate) fn may_step_beside_queue(&self, space: SpaceId) -> bool {
        self.stable_beside_queue(space)
            && self.has_step(space)
            && self
                .subtree(space)
                .into_iter()
                .skip(1)
                .all(|inner| !self.stable_beside_queue(inner) || !self.has_step(inner))
    }

    /// Whether `space`, stable, has a step to take: its own or, at a
    /// barrier, the barrier's (Machine.v `stable_step`), tried on the
    /// machine as it is and given back.
    fn has_step(&self, space: SpaceId) -> bool {
        self.own_step_of(space).is_some() || self.is_barrier(space)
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

    /// A wait on `fact` refused as stuck, with the description of the hole
    /// it is, while the hole's space lives.
    fn stuck_on(&self, fact: crate::Fact) -> Failure {
        let described = match fact {
            crate::Fact::Made(hole) => self.description(hole),
            _ => None,
        };
        Failure::Stuck {
            waited: Some(fact),
            described,
        }
    }

    /// What the tasks of a space refused as stuck waited on, by the block
    /// whose work each task's space is, with the questions open around
    /// the task, the task at the earliest place first. Then what the
    /// scripts of the spaces inside it, itself included, wait for the
    /// store around to bind, by the block each works for.
    fn waited(&self, space: SpaceId) -> Vec<(crate::Key, Failure, crate::Open)> {
        let mut blocked: Vec<TaskId> = self
            .tasks_within(space)
            .into_iter()
            .filter(|id| !matches!(self.task(*id).state, State::Waiting(_)))
            .collect();
        blocked.sort_by(|one, other| {
            let (one, other) = (
                self.task(*one).context.place,
                self.task(*other).context.place,
            );
            if self.names.earlier(one, other) {
                std::cmp::Ordering::Less
            } else if self.names.earlier(other, one) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        let tasks = blocked.into_iter().flat_map(|id| {
            let block = self.block_around(self.task(id).space);
            let under = self.task(id).context.open;
            let facts = self.wait_facts(id);
            let stuck: Vec<Failure> = if facts.is_empty() {
                vec![Failure::Stuck {
                    waited: None,
                    described: None,
                }]
            } else {
                facts.into_iter().map(|fact| self.stuck_on(fact)).collect()
            };
            block.into_iter().flat_map(move |block| {
                stuck
                    .clone()
                    .into_iter()
                    .map(move |failure| (block, failure, under))
            })
        });
        let scripts = self.subtree(space).into_iter().flat_map(|inner| {
            let block = self.block_around(inner);
            self.space(inner)
                .script
                .clone()
                .into_iter()
                .filter_map(move |hole| {
                    Some((
                        block?,
                        self.stuck_on(crate::Fact::Made(hole)),
                        crate::Open::NONE,
                    ))
                })
        });
        tasks.chain(scripts).collect()
    }

    /// The block whose work `space` is: the block of its try or of its
    /// space.
    pub(crate) fn block_around(&self, space: SpaceId) -> Option<crate::Key> {
        self.chain(space)
            .into_iter()
            .find_map(|inner| match self.space(inner).kind {
                SpaceKind::Try(block) => Some(block),
                SpaceKind::Block(question) => Some(self.block_key_of(question)),
                _ => None,
            })
    }

    /// The step of a stable space: its own, or, at a barrier, the
    /// barrier's decision (Machine.v `stable_step`). The settled walk
    /// (`step_any_space`) takes the spaces innermost first and stops at
    /// the first that steps, so no space inside one that steps has a step.
    /// False where it has none.
    pub(crate) fn step_space(&mut self, space: SpaceId) -> bool {
        self.stable(space) && self.take_space_step(space)
    }

    /// The step of `space`, stable; false where it has none.
    pub(crate) fn take_space_step(&mut self, space: SpaceId) -> bool {
        match self.own_step_of(space) {
            Some(own) => {
                self.take_own_step(space, own);
                true
            }
            None => self.is_barrier(space) && self.barrier_step(space),
        }
    }

    /// A barrier: a block's try, or its space where it has none; or a
    /// trial, which holds its frame's work under what its opener chose and
    /// decides for it until it ends (Machine.v `is_barrier`).
    fn is_barrier(&self, space: SpaceId) -> bool {
        matches!(
            self.space(space).kind,
            SpaceKind::Try(_) | SpaceKind::Block(_) | SpaceKind::Trial
        )
    }

    /// The step a stable space takes of its own, which reads only its own
    /// work (Machine.v `own_step`), where it has one.
    fn own_step_of(&self, space: SpaceId) -> Option<Own> {
        if self.deferring(space) {
            return None;
        }
        if let Some(opener) = self.least_opener(space) {
            return Some(Own::Open(opener));
        }
        let (answer, kind) = (self.space(space).answer, self.space(space).kind);
        match (answer, kind) {
            (Some(Err(refusal)), _) => Some(Own::Give(refusal)),
            (Some(Ok(value)), SpaceKind::Trial) => Some(Own::Keep(value)),
            (Some(Ok(value)), SpaceKind::Round { .. }) => Some(Own::Again(value)),
            (Some(Ok(value)), _) => {
                let blocked = self
                    .tasks_within(space)
                    .into_iter()
                    .any(|id| !matches!(self.task(id).state, State::Waiting(_)));
                let open = !self.children_of(space).is_empty();
                (!blocked && !open && !self.has_choices(space)).then_some(Own::Keep(value))
            }
            (None, _) => None,
        }
    }

    /// `space` takes its own step.
    fn take_own_step(&mut self, space: SpaceId, own: Own) {
        match own {
            Own::Open(opener) => self.open_trial(opener),
            Own::Give(refusal) => self.end(
                space,
                Some((Failure::Refused(refusal), crate::Open::NONE)),
                Err(refusal),
            ),
            Own::Keep(value) => self.keep(space, value),
            Own::Again(value) => {
                let SpaceKind::Round {
                    question, assumed, ..
                } = self.space(space).kind
                else {
                    unreachable!("a round starts again")
                };
                match self.rules.join(question, assumed, value) {
                    Some(joined) => self.restart_round(space, joined),
                    None => self.end(
                        space,
                        None,
                        Self::refused(luminus_rules::Reason::AsksItself),
                    ),
                }
            }
        }
    }

    /// The decision of a barrier, settled, the first that applies: the
    /// least choice inside it runs; else every fact read whole and every
    /// settled value its tasks wait to read is frozen, and the readers go
    /// on; else the earliest settled read of a hole with no value answers
    /// that it is open; else the stuck space earliest in the text inside it
    /// is refused (Machine.v `barrier_step`). It always has one.
    fn barrier_step(&mut self, space: SpaceId) -> bool {
        if !self.choose(space) && !self.freeze(space) && !self.answer_open(space) {
            self.refuse_stuck(space);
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
                    || (self.names.same_place(a.context.place, b.context.place)
                        && self
                            .names
                            .earlier(self.space(a.space).name, self.space(b.space).name));
                if earlier { other } else { least }
            })
    }

    /// The barrier chooses its least choice: the least stage, then the
    /// earliest place in the text, of every space inside it, a choice made
    /// in an action's run at its place in the run under the least place
    /// of the run's posters (Machine.v `item_place`). False where it has
    /// none.
    fn choose(&mut self, space: SpaceId) -> bool {
        let depth = self
            .subtree(space)
            .into_iter()
            .flat_map(|holder| self.space(holder).choices.iter())
            .map(|std::cmp::Reverse(key)| key.place.len())
            .max()
            .unwrap_or(0);
        let runs = self.run_places(space, depth);
        let mut least: Option<(crate::task::ChoiceKey, SpaceId)> = None;
        for holder in self.subtree(space) {
            for std::cmp::Reverse(key) in self.space(holder).choices.iter() {
                let task = self.choices.get(&key.number).expect("the task of a choice");
                let standing = crate::task::ChoiceKey {
                    stage: key.stage,
                    place: self.place_at(&runs, task.context),
                    number: key.number,
                };
                if least.as_ref().is_none_or(|(first, _)| standing < *first) {
                    least = Some((standing, holder));
                }
            }
        }
        let Some((key, holder)) = least else {
            return false;
        };
        self.space_mut(holder)
            .choices
            .retain(|std::cmp::Reverse(other)| other.number != key.number);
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

    /// A task of `space` at `context` posted the run `run`: where it
    /// stood is kept with the space, inside the run it stood in where it
    /// stood in one (Machine.v `poster`).
    pub(crate) fn record_poster(&mut self, id: TaskId, space: SpaceId, run: crate::Key) {
        let context = self.task(id).context;
        let mut steps = self.names.steps(context.place);
        let outer = context.run.map(|inside_of| {
            steps.truncate(steps.len() - inside_of.outside as usize);
            inside_of.action
        });
        steps.reverse();
        self.space_mut(space).posters.push(crate::spaces::Poster {
            run,
            inside: steps,
            outer,
        });
    }

    /// Where each run stands at the barrier `barrier`, its steps outermost
    /// first, read up to `depth` runs deep (Machine.v `run_place`, whose
    /// fuel is the depth): level by level, each run at the least place of
    /// the tasks inside the barrier that posted it, a poster that stood in
    /// a run read under where that run stood a level before.
    fn run_places(
        &self,
        barrier: SpaceId,
        depth: usize,
    ) -> Vec<luminus_structures::Map<crate::Key, Vec<u32>>> {
        let posters: Vec<crate::spaces::Poster> = self
            .subtree(barrier)
            .into_iter()
            .flat_map(|inner| self.space(inner).posters.iter().cloned())
            .collect();
        let mut levels = vec![luminus_structures::Map::new()];
        for _ in 0..depth {
            let before: &luminus_structures::Map<crate::Key, Vec<u32>> =
                levels.last().expect("a level");
            let mut level: luminus_structures::Map<crate::Key, Vec<u32>> =
                luminus_structures::Map::new();
            for poster in &posters {
                let place = match poster.outer {
                    None => poster.inside.clone(),
                    Some(outer) => match before.get(&outer) {
                        Some(around) => around.iter().chain(&poster.inside).copied().collect(),
                        None => continue,
                    },
                };
                if level.get(&poster.run).is_none_or(|least| place < *least) {
                    level.insert(poster.run, place);
                }
            }
            levels.push(level);
        }
        levels
    }

    /// Where a task at `context` stands at a barrier whose runs stand at
    /// `runs`, its steps outermost first: in a run, its place inside the
    /// run under where the run stands, read as many runs deep as its place
    /// has steps (Machine.v `item_place`).
    fn place_at(
        &self,
        runs: &[luminus_structures::Map<crate::Key, Vec<u32>>],
        context: Context,
    ) -> Vec<u32> {
        let mut steps = self.names.steps(context.place);
        if let Some(run) = context.run {
            let depth = steps.len().min(runs.len() - 1);
            if let Some(place) = runs[depth].get(&run.action) {
                let mut place = place.clone();
                steps.truncate(steps.len() - run.outside as usize);
                place.extend(steps.into_iter().rev());
                return place;
            }
        }
        steps.reverse();
        steps
    }

    /// Whether a choice is left inside `space`.
    pub(crate) fn has_choices(&self, space: SpaceId) -> bool {
        self.subtree(space)
            .into_iter()
            .any(|inner| !self.space(inner).choices.is_empty())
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

    /// Refuses the stuck space earliest in the text inside `space`, logging
    /// what its tasks waited on.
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
        let waited = self.waited(earliest);
        let answer = self.stuck_with(earliest, &waited);
        self.log_failures_first(waited);
        self.end(earliest, None, answer);
    }

    // ------------------------------------------------------------ trials

    /// A task of a later stage at an attempt opens a trial, as a step of
    /// its settled frame: the trial takes what is inside the frame, and a
    /// copy is set aside (Machine.v `attempted`, `Trial`).
    fn open_trial(&mut self, opener: TaskId) {
        let frame = self.task(opener).space;
        let (tasks_before, spaces_before) = (self.tasks_born, self.born);
        let frame_choices = self.space(frame).choices.clone();
        let context: Context = self.task(opener).context;
        let name = self.names.advance(context.place);
        let trial = self.add_space_around_inside(name, frame, SpaceKind::Trial);
        if let State::Perform(luminus_rules::Verb::Open(_, order)) = self.task(opener).state {
            self.opened_in(trial, order);
        }
        // What was inside the frame is inside the trial.
        let inside: Vec<TaskId> = self
            .tasks_within(frame)
            .into_iter()
            .filter(|id| *id != opener)
            .collect();
        for id in self.members_of(frame) {
            if id != opener {
                self.task_mut(id).space = trial;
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
        self.begin_trail(
            trial,
            frame,
            opener,
            tasks_before,
            spaces_before,
            frame_choices,
        );
        for id in inside {
            self.recount_anew(id);
        }
        self.recount_scripts_within(trial);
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
        task.state = State::Resume(luminus_rules::Reply::Run);
        self.ready(opener);
    }
}

/// The step a space takes of its own (Machine.v `own_step`).
#[derive(Clone, Copy)]
enum Own {
    /// Open the trial a task of its attempt waits to open.
    Open(TaskId),
    /// Give its body's refusal.
    Give(luminus_rules::Refusal),
    /// Keep a trial whose body answered, or a space whose body answered
    /// with nothing blocked, open or left to choose inside it.
    Keep(ValueId),
    /// Start a round again from what it answered.
    Again(ValueId),
}
