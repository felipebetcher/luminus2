//! Stability, and the step a settled space takes (Machine.v "stability"
//! and `group_step`).
//!
//! A space is stable where nothing inside it can step and every task
//! blocked inside it waits on a fact made inside its frame, on a fact of a
//! block that has left, or on a cell no step can tell. It settles where it
//! is stable and no space inside it is, but a round that defers; only then
//! it takes a step of its own: it opens the trial a task of it waits to
//! open, gives its body's refusal, keeps a trial, starts a round again,
//! chooses its least choice, commits, freezes a fact read whole
//! (`freezing.rs`), or refuses one stuck space.
//!
//! A trial takes what is inside its frame; how it gives it back where it
//! fails is its trail (`trail.rs`).
//!
//! Time, for now as Machine.v: O(every task and space) to tell whether a
//! space is stable.

use luminus_rules::Runs;
use luminus_rules::{Rules, Stage};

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
                Some(Wait::Fact(_)) => self.wait_facts(id).into_iter().any(|fact| {
                    self.untold(fact) || self.made_inside(home, fact) || self.has_left(fact)
                }),
            }
        }) && self.subtree(space).into_iter().all(|inner| {
            self.script_by_scan(inner)
                .into_iter()
                .all(|hole| self.made_inside(home, crate::Fact::Made(hole)))
        })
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
        let facts = self.wait_facts(id);
        if facts.is_empty()
            || facts
                .iter()
                .any(|fact| self.untold(*fact) || self.has_left(*fact))
        {
            return Vec::new();
        }
        let mut spaces = Vec::new();
        let mut at = Some(task.space);
        while let Some(space) = at
            && !facts
                .iter()
                .any(|fact| self.made_inside(self.frame_of(space), *fact))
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

    /// Settled and not deferring, as Machine.v says it, by a scan of every
    /// task and space inside: whether `space` may take its step while tasks
    /// outside it can step, which are counted nowhere.
    pub(crate) fn may_step_by_scan(&self, space: SpaceId) -> bool {
        self.stable_by_scan(space)
            && !self.deferring_by(space, Self::stable_by_scan)
            && self.subtree(space).into_iter().skip(1).all(|inner| {
                !self.stable_by_scan(inner) || self.deferring_by(inner, Self::stable_by_scan)
            })
    }

    /// Stable, with no stable space inside it but a round that defers:
    /// `blocking` is the least entry of the stable spaces met before it
    /// that do not defer, every one after its entry, so one inside it is
    /// before its exit.
    fn settled(&self, space: SpaceId, blocking: Option<luminus_structures::Label>) -> bool {
        self.stable(space)
            && blocking
                .is_none_or(|entry| !self.order.precedes(entry, self.space(space).labels.exit))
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

    /// The step of a settled space; false where it has none.
    pub(crate) fn step_space(
        &mut self,
        space: SpaceId,
        blocking: Option<luminus_structures::Label>,
    ) -> bool {
        if !self.settled(space, blocking) || self.deferring(space) {
            return false;
        }
        self.take_space_step(space)
    }

    /// The step of `space`, settled; false where it has none.
    pub(crate) fn take_space_step(&mut self, space: SpaceId) -> bool {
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
            (Some(Err(refusal)), _) => self.end(
                space,
                Some((Failure::Refused(refusal), crate::Open::NONE)),
                Err(refusal),
            ),
            (Some(Ok(value)), SpaceKind::Trial) => self.keep(space, value),
            (
                Some(Ok(value)),
                SpaceKind::Round {
                    question, assumed, ..
                },
            ) => match self.rules.join(question, assumed, value) {
                Some(joined) => self.restart_round(space, joined),
                None => self.end(
                    space,
                    None,
                    Self::refused(luminus_rules::Reason::AsksItself),
                ),
            },
            (_, SpaceKind::Round { .. }) => return false,
            (_, SpaceKind::Trial) | (None, SpaceKind::Block(_)) => {
                if !self.choose(space) {
                    self.freeze_or_refuse(space);
                }
            }
            (Some(Ok(value)), _) => {
                if !self.choose(space) {
                    if !blocked && !open {
                        self.keep(space, value)
                    } else {
                        self.freeze_or_refuse(space)
                    }
                }
            }
            // A body that waits only on a read of a total gives nothing
            // more before it: the space chooses its items, and freezes once
            // none is left.
            (None, SpaceKind::Attempt | SpaceKind::Try(_)) if self.body_reads_total(space) => {
                if !self.choose(space) {
                    self.freeze_or_refuse(space);
                }
            }
            _ => self.freeze_or_refuse(space),
        }
        true
    }

    /// Whether the body of `space` waits on a read of a total: a fact read
    /// whole, or the value a hole is settled at (Machine.v
    /// `body_reads_total`).
    fn body_reads_total(&self, space: SpaceId) -> bool {
        let Some(task) = self
            .space(space)
            .waiter
            .and_then(|body| self.tasks.get(body))
        else {
            return false;
        };
        self.within(task.space, space)
            && match task.state {
                State::Perform(luminus_rules::Verb::Ask(luminus_rules::Asking::Settled(_))) => true,
                State::Perform(luminus_rules::Verb::Ask(luminus_rules::Asking::Final(fact))) => {
                    self.whole(self.fact_seen(fact)).is_some()
                }
                _ => false,
            }
    }

    /// The last step of a settled space but a refusal is to freeze a fact
    /// read whole; else it refuses one stuck space.
    fn freeze_or_refuse(&mut self, space: SpaceId) {
        if !self.freeze(space) {
            self.refuse_stuck(space);
        }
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

    /// The attempt chooses its least choice: the least stage, then the
    /// earliest place in the text. Its choices are its own and those of
    /// the rounds in it. False where it has none.
    fn choose(&mut self, space: SpaceId) -> bool {
        let Some(holder) = self
            .choice_holders(space)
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

    /// The spaces whose choices the attempt `space` chooses: its own and
    /// the rounds in it.
    fn choice_holders(&self, space: SpaceId) -> Vec<SpaceId> {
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
        holders
    }

    /// Whether a choice of the attempt `space` is left.
    pub(crate) fn has_choices(&self, space: SpaceId) -> bool {
        self.choice_holders(space)
            .into_iter()
            .any(|holder| !self.space(holder).choices.is_empty())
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
        self.enlist(opener);
        self.ready(opener);
    }
}
