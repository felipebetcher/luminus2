//! The engine's state and its step (`Engine.v`, "the parts of a state",
//! "the step"): every block with its store and the work of its groups,
//! Root's facts, the tasks, the attempts waiting for their groups, the
//! choices not taken, the copies trials set aside, the verdicts and the
//! fault.
//!
//! **A state is copied whole** (`copy`): its stores and tasks, each task's
//! frames copied in the listing's tables, so a trial sets aside a copy of
//! what it takes and the reference takes each step enabled in a state from
//! a copy of it. The table that names holes is not in it: a name numbers
//! one hole in every copy (`reading.rs`).
//!
//! **The index of readers.** A task that cannot step waits on targets
//! (`waits_on`): a fact, the class of a hole in its view, a hole not made
//! or not decided yet. The state keeps, for each target, the tasks waiting
//! on it, and a list of the tasks that may step (`ready`). A store says
//! what each tell changed (`store::Change`): a class made one with
//! another, a hole made or decided, a fact told; those wake the tasks that
//! wait on them and no others (`waits_on_is_enough`). A task whose chain
//! changes (a group kept or a trial opened around it) or that a barrier
//! answers is taken up again. A class is named in the index by its root in
//! the waiter's view: a merge in any view of the chain reaches the
//! waiter's view as a merge of that root (`store.rs`, views as chains).
//!
//! **The step.** The engine's order takes a task that may step, else the
//! decision of a settled group (`steps`): propagation first, then one
//! decision, which is one of the orders `Engine.v` allows. A drawn order
//! takes any step enabled, a task's or a group's, each as likely.
//!
//! **The end of a step.** What the step changed is kept for the faults
//! the next step reads first (`Suspects`, `faults.rs`), and a view that
//! merged a class on a cycle meets it (`step_ends`).
//!
//! Time: a task's step, the cost of its verb; a wake, one lookup of each
//! target changed. A decision is found by a census of each block
//! (`stability.rs`), each of its tasks and groups read once. The end of a
//! step, the walks from the classes it merged (`Store::cycle_through`),
//! and a view's every equation where one lies on a cycle.

use std::any::TypeId;

use luminus_rules::engine::{Answer, Candidate, Owned, Posed, Reply, Rules, Step, ValueId, Verb};
use luminus_rules::{Hole, NoRule, Place, Refusal, Runs, refusal};
use luminus_structures::Map;

use crate::Counts;
use crate::explanation::{Met, Source, Sources, Subject};
use crate::groups::{Aside, Work};
use crate::language::Language;
use crate::reading::Reading;
use crate::store::{Change, Facts, GroupIndex, Store};
use crate::tasks::{Frame, Program, Run, Task, Waiter};

pub(crate) type Words<'w, W, R> = Reading<'w, W, R>;

/// A group: its block, and its place in the block's store. Root is no
/// group of a store: it is around every block's group.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct At {
    pub(crate) block: u32,
    pub(crate) group: GroupIndex,
}

/// A name of a task or a group: where it stands in its run
/// (`Engine.v`, `name`, `gid`), written from the run's name to the
/// position in it, the model's list read from its end. A step that names
/// advances the position by two; an action's run is named under the mark
/// 1, an equation's under 3, a trial under 5. Only the engine's own
/// choices read its order (`earlier`): the order of the vector.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct Name(pub(crate) Vec<u64>);

impl Name {
    /// The next position (`advance`).
    pub(crate) fn advance(&self) -> Name {
        let mut next = self.0.clone();
        match next.last_mut() {
            Some(last) => *last += 2,
            None => next.push(2),
        }
        Name(next)
    }

    /// The position `mark` under this name (`mark :: name`).
    pub(crate) fn under(&self, mark: u64) -> Name {
        let mut next = self.0.clone();
        next.push(mark);
        Name(next)
    }

    /// Whether the position is the first of its run.
    pub(crate) fn first(&self) -> bool {
        self.0.last() == Some(&0)
    }
}

/// What a wait is on (`Engine.v`, `target`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Target {
    Fact(Owned),
    Hole(Hole),
}

/// What the index of readers is keyed by: a fact, a class by its root in
/// the waiter's view, or a hole made or decided.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Key {
    Fact(Owned),
    Class(u32, ValueId),
    Hole(u32, Hole),
}

/// A block: the question it was asked as, its store, the work of each of
/// its groups (by the group's place in the store), its verdict once it
/// has left, and, where the explanation refused it, what the world said
/// of each of its roots, the least first.
pub(crate) struct Block<L: Language> {
    pub(crate) posed: Posed,
    pub(crate) store: Store<L>,
    pub(crate) work: Vec<Option<Work>>,
    pub(crate) verdict: Option<Answer>,
    pub(crate) errors: Vec<Refusal>,
}

impl<L: Language> Clone for Block<L> {
    fn clone(&self) -> Self {
        Block {
            posed: self.posed,
            store: self.store.clone(),
            work: self.work.clone(),
            verdict: self.verdict,
            errors: self.errors.clone(),
        }
    }
}

/// The state of a run (`Engine.v`, `state`).
pub(crate) struct State<L: Language> {
    pub(crate) blocks: Vec<Block<L>>,
    /// Root's layer: the facts blocks gave.
    pub(crate) root: Facts<L>,
    /// The tasks, by their place; none where a task ended.
    pub(crate) tasks: Vec<Option<Task>>,
    /// Places a task left, some taken again since: a place is taken from
    /// here where it is still free.
    pub(crate) free: Vec<u32>,
    /// The places of the tasks that may step.
    pub(crate) ready: Vec<u32>,
    /// The tasks waiting on each target.
    pub(crate) waits: Map<Key, Vec<u32>>,
    pub(crate) awaiting: Vec<Waiter>,
    /// The choices posted and not taken, each with the group it was posted
    /// in.
    pub(crate) choices: Vec<(At, Posed)>,
    pub(crate) aside: Vec<Aside<L>>,
    pub(crate) faulted: Option<crate::Fault>,
    /// What the last step changed that a fault may read (`faults.rs`).
    pub(crate) suspects: Suspects,
}

/// What a step changed that a fault may read: the blocks whose store
/// changed.
#[derive(Clone, Default)]
pub(crate) struct Suspects {
    pub(crate) blocks: Vec<u32>,
}

impl Suspects {
    /// `block`'s store changed.
    pub(crate) fn block(&mut self, block: u32) {
        if !self.blocks.contains(&block) {
            self.blocks.push(block);
        }
    }
}

/// The engine: the language as it reads it, the listing's tables of
/// frames, and the state.
pub(crate) struct Engine<'w, W: Runs + 'w, R: Rules<'w, W>> {
    pub(crate) reading: Reading<'w, W, R>,
    pub(crate) frames: R::Frames,
    pub(crate) state: State<Words<'w, W, R>>,
    /// The rules of each kind of question for each kind of subject, in
    /// the order they are tried: the listing's, read once.
    candidates: Map<(TypeId, Option<TypeId>), Vec<Candidate>>,
    pub(crate) counts: Counts,
    /// The classes made one with another in the step being taken, each by
    /// the group whose view joined them and a root it had: only through
    /// them can a cycle be new.
    merged: Vec<(At, ValueId)>,
    pub(crate) steps: u64,
    /// The order drawn, where one is: the state of its generator.
    pub(crate) drawn: Option<u64>,
    /// Whether the run explains (`Engine.v`, `mode`): it takes one
    /// order, and keeps the conflicts of each block's own work.
    pub(crate) explaining: bool,
    /// The blocks asked, to ask them again explaining.
    asked: Vec<Posed>,
    /// The measure of the barrier alternative: each task's round, the
    /// round of the last tell of each hole, the round of the step being
    /// taken and the most any task reached.
    pub(crate) rounds: Vec<u32>,
    pub(crate) hole_rounds: Map<ValueId, u32>,
    pub(crate) current_round: u32,
    pub(crate) max_round: u32,
    /// The barrier prototype's trace (`trace.rs`), where it is asked.
    pub(crate) trace: crate::trace::Trace,
}

/// A step the engine may take (`Engine.v`, `steps`): a task's, or a
/// group's decision.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Move {
    Task(u32),
    Group(At),
    /// The fault the state holds ends the run.
    Fault,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// Each block's question asked once, by a task in a group of the
    /// block's own (`Engine.v`, `start`).
    pub(crate) fn start(rules: R, world: &'w W, blocks: &[Posed]) -> Self {
        Engine {
            reading: Reading::new(rules, world),
            frames: R::Frames::default(),
            state: Self::started(blocks, false),
            candidates: Map::new(),
            counts: Counts::default(),
            merged: Vec::new(),
            steps: 0,
            drawn: None,
            explaining: false,
            asked: blocks.to_vec(),
            rounds: Vec::new(),
            hole_rounds: Map::new(),
            current_round: 0,
            max_round: 0,
            trace: crate::trace::Trace::default(),
        }
    }

    /// The state each block's question is asked in, explaining or not.
    fn started(blocks: &[Posed], explaining: bool) -> State<Words<'w, W, R>> {
        let mut state = State {
            blocks: Vec::new(),
            root: Map::new(),
            tasks: Vec::new(),
            free: Vec::new(),
            ready: Vec::new(),
            waits: Map::new(),
            awaiting: Vec::new(),
            choices: Vec::new(),
            aside: Vec::new(),
            faulted: None,
            suspects: Suspects::default(),
        };
        for (index, posed) in blocks.iter().enumerate() {
            let block = u32::try_from(index).expect("fewer than 2^32 blocks");
            let store = Store::new(explaining);
            let at = At {
                block,
                group: store.block(),
            };
            let gid = Name(vec![u64::from(block) + 1]);
            state.blocks.push(Block {
                posed: *posed,
                store,
                work: vec![Some(Work::new(
                    gid.clone(),
                    crate::groups::GroupKind::Block,
                    None,
                ))],
                verdict: None,
                errors: Vec::new(),
            });
            let task = Task {
                program: Program::Verb(Verb::Ask(*posed)),
                run: None,
                stack: vec![Frame::Block(block)],
                asked: Vec::new(),
                group: at,
                name: gid.under(0),
                works_for: block,
                origin: crate::tasks::Origin::Own,
                depends: Sources::NONE,
            };
            let id = u32::try_from(state.tasks.len()).expect("fewer than 2^32 tasks");
            state.tasks.push(Some(task));
            state.ready.push(id);
        }
        state
    }

    /// The run asked again, explaining: the state of the run left given
    /// back, and each block's question asked once more. The table of holes
    /// stays, as it names each hole by what was said of it.
    pub(crate) fn explain(&mut self) {
        let left = std::mem::replace(&mut self.state, Self::started(&self.asked, true));
        self.drop_state(left);
        self.explaining = true;
        self.merged.clear();
    }

    // ------------------------------------------------------------ runs

    /// The rules of `posed`'s kind for its subject, in the order they are
    /// tried: the more precise first.
    fn candidates_of(&mut self, posed: Posed) -> &[Candidate] {
        let subject = self.reading.rules.declared(posed).and_then(|d| d.subject);
        let key = (posed.kind(), subject);
        if !self.candidates.contains_key(&key) {
            let mut found = Vec::new();
            self.reading
                .rules
                .candidates(posed.kind(), subject, &mut found);
            found.sort_by_key(|candidate| std::cmp::Reverse(candidate.rank));
            self.candidates.insert(key, found);
        }
        &self.candidates[&key]
    }

    /// The candidate `at` of `posed` started: its guard where it has one.
    fn start_candidate(&mut self, posed: Posed, at: u32) -> Option<Run> {
        let candidate = *self.candidates_of(posed).get(at as usize)?;
        let frame = if candidate.guarded {
            self.reading
                .rules
                .start_guard(&mut self.frames, candidate.rule, posed)
        } else {
            self.reading
                .rules
                .start(&mut self.frames, candidate.rule, posed)
        };
        Some(Run {
            frame,
            rule: Some(crate::tasks::Dispatch {
                posed,
                at,
                guarding: candidate.guarded,
            }),
        })
    }

    /// The run of `posed`'s rule, a question's or an action's, taken to
    /// its first verb (`rule`, `perform`). What no rule applies to is
    /// refused as the listing refuses it (`NoRule`).
    pub(crate) fn start_rule(&mut self, posed: Posed) -> (Program, Option<Run>) {
        match self.start_candidate(posed, 0) {
            Some(run) => self.take_up(run, Reply::Start),
            None => (Program::Ret(Err(refusal(NoRule))), None),
        }
    }

    /// The language's equation of `one` and `other` taken to its first
    /// verb (`equation`).
    pub(crate) fn start_equation(
        &mut self,
        one: ValueId,
        other: ValueId,
    ) -> (Program, Option<Run>) {
        let frame = self
            .reading
            .rules
            .start_equation(&mut self.frames, one, other)
            .expect("an equation of a language with a solution");
        self.take_up(Run { frame, rule: None }, Reply::Start)
    }

    /// `run` taken up with `reply` until it waits on a verb of the model,
    /// or answers. A description, and a set read in order, are answered
    /// where they are asked: they read content, which never changes. A guard that says no passes to the next rule; one that
    /// says yes starts its rule.
    pub(crate) fn take_up(&mut self, mut run: Run, mut reply: Reply) -> (Program, Option<Run>) {
        loop {
            let step: Step =
                self.reading
                    .rules
                    .resume(&mut self.frames, run.frame, reply, self.reading.world);
            match step {
                Step::Yielded(Verb::Description(hole)) => {
                    reply = Reply::Datum(self.reading.holes.description(hole));
                }
                Step::Yielded(Verb::InOrder(order)) => {
                    reply = self.reading.ordered(|contents| {
                        luminus_rules::engine::in_order(order, self.reading.world.kept(), contents)
                    });
                }
                Step::Yielded(Verb::Close(answer)) => {
                    self.reading.rules.remove(&mut self.frames, run.frame);
                    return (Program::Ret(answer), None);
                }
                Step::Yielded(verb) => return (Program::Verb(verb), Some(run)),
                Step::Complete(answer) => {
                    self.reading.rules.remove(&mut self.frames, run.frame);
                    let Some(dispatch) = run.rule.filter(|d| d.guarding) else {
                        return (Program::Ret(answer), None);
                    };
                    let applies = match answer {
                        Ok(word) => Reading::<W, R>::erased(TypeId::of::<bool>(), word)
                            .read::<bool>()
                            .expect("a guard answers whether its rule applies"),
                        Err(refusal) => return (Program::Ret(Err(refusal)), None),
                    };
                    let next = if applies {
                        let candidate = self.candidates_of(dispatch.posed)[dispatch.at as usize];
                        let frame = self.reading.rules.start(
                            &mut self.frames,
                            candidate.rule,
                            dispatch.posed,
                        );
                        Some(Run {
                            frame,
                            rule: Some(crate::tasks::Dispatch {
                                guarding: false,
                                ..dispatch
                            }),
                        })
                    } else {
                        self.start_candidate(dispatch.posed, dispatch.at + 1)
                    };
                    match next {
                        Some(started) => {
                            run = started;
                            reply = Reply::Start;
                        }
                        None => return (Program::Ret(Err(refusal(NoRule))), None),
                    }
                }
            }
        }
    }

    /// A copy of `run`'s frame in the listing's tables.
    pub(crate) fn copy_run(&mut self, run: Run) -> Run {
        Run {
            frame: self.reading.rules.copy(&mut self.frames, run.frame),
            rule: run.rule,
        }
    }

    fn remove_run(&mut self, run: Option<Run>) {
        if let Some(run) = run {
            self.reading.rules.remove(&mut self.frames, run.frame);
        }
    }

    /// A copy of `task`, its frames copied.
    pub(crate) fn copy_task(&mut self, task: &Task) -> Task {
        let mut copy = task.clone();
        copy.run = task.run.map(|run| self.copy_run(run));
        for frame in &mut copy.stack {
            if let Frame::Back { asker, .. } | Frame::Round { asker, .. } = frame {
                *asker = asker.map(|run| Run {
                    frame: self.reading.rules.copy(&mut self.frames, run.frame),
                    rule: run.rule,
                });
            }
        }
        copy
    }

    /// `task`'s frames given back to the listing's tables.
    pub(crate) fn drop_task(&mut self, task: Task) {
        self.remove_run(task.run);
        for frame in task.stack {
            if let Frame::Back { asker, .. } | Frame::Round { asker, .. } = frame {
                self.remove_run(asker);
            }
        }
    }

    // ------------------------------------------------------------ tasks

    /// `task` added, as one that may step.
    pub(crate) fn add_task(&mut self, task: Task) -> u32 {
        let mut free = None;
        while let Some(id) = self.state.free.pop() {
            if self.state.tasks[id as usize].is_none() {
                free = Some(id);
                break;
            }
        }
        let id = match free {
            Some(free) => {
                self.state.tasks[free as usize] = Some(task);
                free
            }
            None => {
                self.state.tasks.push(Some(task));
                u32::try_from(self.state.tasks.len() - 1).expect("fewer than 2^32 tasks")
            }
        };
        self.state.ready.push(id);
        self.trace.woken(id);
        if self.rounds.len() <= id as usize {
            self.rounds.resize(id as usize + 1, 0);
        }
        self.rounds[id as usize] = self.current_round;
        id
    }

    pub(crate) fn task(&self, id: u32) -> &Task {
        self.state.tasks[id as usize]
            .as_ref()
            .expect("a task of the state")
    }

    pub(crate) fn task_mut(&mut self, id: u32) -> &mut Task {
        self.state.tasks[id as usize]
            .as_mut()
            .expect("a task of the state")
    }

    /// The task at `id` taken out of the state, its frames still held.
    pub(crate) fn take_task(&mut self, id: u32) -> Task {
        self.state.free.push(id);
        self.state.tasks[id as usize]
            .take()
            .expect("a task of the state")
    }

    /// The task at `id` ended, its frames given back.
    pub(crate) fn end_task(&mut self, id: u32) {
        let task = self.take_task(id);
        self.drop_task(task);
    }

    /// The places of every task.
    pub(crate) fn task_ids(&self) -> Vec<u32> {
        (0..self.state.tasks.len())
            .filter(|id| self.state.tasks[*id].is_some())
            .map(|id| u32::try_from(id).expect("fewer than 2^32 tasks"))
            .collect()
    }

    /// The task at `id` taken up again: it may step.
    pub(crate) fn wake_task(&mut self, id: u32) {
        self.trace.woken(id);
        self.state.ready.push(id);
    }

    /// Every task waiting on `key` taken up again.
    fn wake(&mut self, key: Key) {
        if let Some(waiting) = self.state.waits.remove(&key) {
            for id in &waiting {
                self.trace.woken(*id);
            }
            self.state.ready.extend(waiting);
        }
    }

    /// What each store changed, read: the tasks waiting on it woken; and
    /// the equations each posted, each run as a task.
    pub(crate) fn after_tells(&mut self) {
        for block in 0..self.state.blocks.len() {
            let changes = std::mem::take(&mut self.state.blocks[block].store.changes);
            let block = u32::try_from(block).expect("fewer than 2^32 blocks");
            for change in changes {
                let key = match change {
                    Change::Class(group, root) => {
                        self.merged.push((At { block, group }, root));
                        self.state.suspects.block(block);
                        Key::Class(block, root)
                    }
                    Change::Made(hole) | Change::Decided(hole) => Key::Hole(block, hole),
                    Change::Fact(fact) => {
                        self.state.suspects.block(block);
                        Key::Fact(fact)
                    }
                };
                self.wake(key);
            }
            let posted = std::mem::take(&mut self.state.blocks[block as usize].store.tasks);
            for equation in posted {
                self.equation_task(
                    At {
                        block,
                        group: equation.group,
                    },
                    equation.one,
                    equation.other,
                    equation.about,
                );
            }
        }
    }

    /// Root's fact `fact` changed: the tasks waiting on it woken.
    pub(crate) fn root_changed(&mut self, fact: Owned) {
        self.wake(Key::Fact(fact));
    }

    /// The task at `id` cannot step: kept in the index of each target it
    /// waits on.
    pub(crate) fn wait(&mut self, id: u32) {
        let task = self.task(id);
        let group = task.group;
        let targets = self.waits_on(task);
        let class = self.wakes_on_any(id);
        for target in targets {
            let key = match target {
                Target::Fact(fact) => Key::Fact(fact),
                Target::Hole(hole) if class => {
                    let root = self.state.blocks[group.block as usize]
                        .store
                        .class_root(group.group, self.reading.hole_value(hole));
                    Key::Class(group.block, root)
                }
                Target::Hole(hole) => Key::Hole(group.block, hole),
            };
            let waiting = self.state.waits.entry(key).or_default();
            if !waiting.contains(&id) {
                waiting.push(id);
            }
        }
    }

    // ------------------------------------------------------------ groups

    pub(crate) fn store(&self, block: u32) -> &Store<Words<'w, W, R>> {
        &self.state.blocks[block as usize].store
    }

    /// The language and a block's store, to tell in it.
    pub(crate) fn split(
        &mut self,
        block: u32,
    ) -> (&Reading<'w, W, R>, &mut Store<Words<'w, W, R>>) {
        (&self.reading, &mut self.state.blocks[block as usize].store)
    }

    pub(crate) fn work(&self, at: At) -> &Work {
        self.state.blocks[at.block as usize].work[at.group.0 as usize]
            .as_ref()
            .expect("a group of the state")
    }

    pub(crate) fn work_mut(&mut self, at: At) -> &mut Work {
        self.state.blocks[at.block as usize].work[at.group.0 as usize]
            .as_mut()
            .expect("a group of the state")
    }

    pub(crate) fn exists(&self, at: At) -> bool {
        self.state.blocks[at.block as usize]
            .work
            .get(at.group.0 as usize)
            .is_some_and(Option::is_some)
    }

    /// Every group of the state.
    pub(crate) fn groups(&self) -> Vec<At> {
        let mut found = Vec::new();
        for (block, held) in self.state.blocks.iter().enumerate() {
            for (index, work) in held.work.iter().enumerate() {
                if work.is_some() {
                    found.push(At {
                        block: u32::try_from(block).expect("fewer than 2^32 blocks"),
                        group: GroupIndex(u32::try_from(index).expect("fewer than 2^32 groups")),
                    });
                }
            }
        }
        found
    }

    /// The group around `at`; none where it is a block's, under Root.
    pub(crate) fn up(&self, at: At) -> Option<At> {
        self.store(at.block).group(at.group).up.map(|group| At {
            block: at.block,
            group,
        })
    }

    /// Whether `at` is `around` or inside it.
    pub(crate) fn within(&self, at: At, around: At) -> bool {
        at.block == around.block && self.store(at.block).within(at.group, around.group)
    }

    pub(crate) fn strictly(&self, at: At, around: At) -> bool {
        at != around && self.within(at, around)
    }

    pub(crate) fn failed_at(&self, at: At) -> bool {
        self.store(at.block).failed_at(at.group)
    }

    /// `at` and every group around it, innermost first, as `At`s.
    pub(crate) fn chain(&self, at: At) -> Vec<At> {
        self.store(at.block)
            .group(at.group)
            .chain
            .iter()
            .rev()
            .map(|group| At {
                block: at.block,
                group: *group,
            })
            .collect()
    }

    /// The block that owns `fact`: the block asked as the question that
    /// names it, else the block asked as a question of the same datum
    /// (`boundary.md`, a block whose rule opens no try).
    pub(crate) fn owner(&self, fact: Owned) -> Option<u32> {
        let block = fact.block();
        let found = self
            .state
            .blocks
            .iter()
            .position(|b| b.posed == block)
            .or_else(|| {
                self.state
                    .blocks
                    .iter()
                    .position(|b| b.posed.word() == block.word())
            })?;
        Some(u32::try_from(found).expect("fewer than 2^32 blocks"))
    }

    /// Whether `block` has left (`gone`).
    pub(crate) fn gone(&self, block: u32) -> bool {
        self.state.blocks[block as usize].verdict.is_some()
    }

    /// Where a choice or an action stands.
    pub(crate) fn place_of(&self, posed: Posed) -> Option<Place> {
        self.reading.place(posed)
    }

    // ------------------------------------------------------------ the step

    /// The end of every step (`Engine.v`, `step_ends`, `refuted`): every
    /// group whose view holds a cycle its group around does not meets it,
    /// the earliest first; one whose view marks the cycle's class already
    /// is not taken again. A cycle is new only in a view that made two
    /// classes one in the step, and through a class it made one: a view
    /// around that held one has failed, or marks it, as the end of every
    /// step leaves it, and so has every group inside it. So the view is
    /// read only where a class merged in it or around it lies on a cycle
    /// (`cycle_through`).
    fn step_ends(&mut self) {
        let merged = std::mem::take(&mut self.merged);
        let mut views: Vec<At> = Vec::new();
        for (at, _) in &merged {
            if !views.contains(at) {
                views.push(*at);
            }
        }
        let mut found: Vec<(Name, At, Hole)> = Vec::new();
        for at in views {
            if !self.exists(at) || self.failed_at(at) {
                continue;
            }
            let store = self.store(at.block);
            let through = merged
                .iter()
                .filter(|(around, _)| {
                    around.block == at.block && store.within(at.group, around.group)
                })
                .map(|(_, root)| *root);
            if !store.cycle_through(&self.reading, at.group, through) {
                debug_assert!(
                    self.refutation(at).is_none(),
                    "a cycle through no class the step merged (`cycle_through`)"
                );
                continue;
            }
            if let Some(hole) = self.refutation(at) {
                found.push((self.work(at).gid.clone(), at, hole));
            }
        }
        found.sort_by(|a, b| a.0.cmp(&b.0));
        for (_, at, hole) in found {
            if !self.failed_at(at) {
                let cyclic = Subject::Value(self.reading.hole_value(hole));
                let from = self.state.blocks[at.block as usize]
                    .store
                    .kept(Source::Read(cyclic), Sources::NONE);
                self.met_conflict(at, Met::Cycle(hole), from, Some(cyclic));
            }
        }
    }

    /// The cycle `at`'s view holds and the view around does not, by the
    /// least hole of its class, where `at`'s view marks it not already
    /// (`refutation`).
    fn refutation(&self, at: At) -> Option<Hole> {
        let store = self.store(at.block);
        let (hole, _) = store.cycle_in(&self.reading, at.group)?;
        let cyclic = Subject::Value(self.reading.hole_value(hole));
        if store.marked(at.group, cyclic, |met| matches!(met, Met::Cycle(_))) {
            return None;
        }
        let around = store
            .group(at.group)
            .up
            .is_some_and(|up| store.cycle_in(&self.reading, up).is_some());
        (!around).then_some(hole)
    }

    /// The tasks that may step, each found so; each found otherwise kept
    /// in the index of what it waits on.
    fn ready_tasks(&mut self) -> Vec<u32> {
        let mut enabled = Vec::new();
        let ready = std::mem::take(&mut self.state.ready);
        for id in ready {
            if self.state.tasks[id as usize].is_none() || enabled.contains(&id) {
                continue;
            }
            if self.plan(id).is_some() {
                enabled.push(id);
            } else {
                self.wait(id);
            }
        }
        enabled
    }

    /// One step, in the engine's order or the order drawn; false where
    /// none is left.
    pub(crate) fn step(&mut self) -> bool {
        if self.state.faulted.is_some() {
            return false;
        }
        if let Some(fault) = self.fault_now() {
            self.trace_fault(fault);
            self.take(Move::Fault);
            return true;
        }
        let chosen = match self.drawn {
            _ if self.explaining => self.explaining_move(),
            None => self.engine_move(),
            Some(_) if crate::one_order() => self.queue_move(),
            Some(seed) => {
                let tasks = self.ready_tasks();
                let decisions = self.decisions();
                let all = tasks.len() + decisions.len();
                let chosen = (all > 0).then(|| {
                    let next = splitmix(seed);
                    self.drawn = Some(next);
                    let pick = usize::try_from(next % all as u64).expect("a pick below the steps");
                    if pick < tasks.len() {
                        Move::Task(tasks[pick])
                    } else {
                        Move::Group(decisions[pick - tasks.len()])
                    }
                });
                self.state
                    .ready
                    .extend(tasks.iter().filter(|id| chosen != Some(Move::Task(**id))));
                chosen
            }
        };
        let Some(chosen) = chosen else {
            debug_assert!(
                self.task_ids().iter().all(|id| self.plan(*id).is_none()),
                "a task able to step that no change it waited on woke (`waits_on_is_enough`)"
            );
            return false;
        };
        self.take(chosen);
        true
    }

    /// The engine's own step: the task last made ready that can step, each
    /// found unable kept in the index of what it waits on; else the first
    /// group found with a decision.
    fn engine_move(&mut self) -> Option<Move> {
        while let Some(id) = self.state.ready.pop() {
            if self.state.tasks[id as usize].is_none() {
                continue;
            }
            if self.plan(id).is_some() {
                return Some(Move::Task(id));
            }
            self.wait(id);
        }
        (0..self.state.blocks.len())
            .find_map(|block| {
                let block = u32::try_from(block).expect("fewer than 2^32 blocks");
                self.census(block).deciding().next()
            })
            .map(Move::Group)
    }

    /// The queue taken first in, first out: the task made ready first that
    /// can step, each found unable kept in the index of what it waits on;
    /// else the first group found with a decision.
    fn queue_move(&mut self) -> Option<Move> {
        while !self.state.ready.is_empty() {
            let id = self.state.ready.remove(0);
            if self.state.tasks[id as usize].is_none() {
                continue;
            }
            if self.plan(id).is_some() {
                return Some(Move::Task(id));
            }
            self.wait(id);
        }
        (0..self.state.blocks.len())
            .find_map(|block| {
                let block = u32::try_from(block).expect("fewer than 2^32 blocks");
                self.census(block).deciding().next()
            })
            .map(Move::Group)
    }

    /// The round of a read of `hole` by the task at `id`: one after the
    /// last tell of any hole of its class.
    pub(crate) fn round_read(&mut self, id: u32, at: At, hole: Hole) {
        if !crate::steps_are_rounds() {
            return;
        }
        let value = self.reading.hole_value(hole);
        let members = self.store(at.block).class_members(at.group, value);
        let told = members
            .iter()
            .filter_map(|member| self.hole_rounds.get(member).copied())
            .max();
        if let Some(told) = told {
            let round = &mut self.rounds[id as usize];
            *round = (*round).max(told + 1);
            self.max_round = self.max_round.max(*round);
        }
    }

    /// `chosen` taken.
    pub(crate) fn take(&mut self, chosen: Move) {
        self.steps += 1;
        self.current_round = match chosen {
            Move::Task(id) => self.rounds.get(id as usize).copied().unwrap_or(0),
            _ => {
                self.max_round += 1;
                self.max_round
            }
        };
        if chosen != Move::Fault {
            self.state.suspects = Suspects::default();
        }
        match chosen {
            Move::Task(id) => {
                self.trace_move(id);
                let plan = self.plan(id).expect("a task that may step");
                self.apply(id, plan);
                if self
                    .state
                    .tasks
                    .get(id as usize)
                    .is_some_and(Option::is_some)
                {
                    self.state.ready.push(id);
                }
            }
            Move::Group(at) => {
                let decision = self.group_decision(at).expect("a group that may decide");
                self.trace.tag_now = None;
                self.decide_group(at, decision);
            }
            Move::Fault => {
                let fault = self.fault_now().expect("a fault the state holds");
                self.fault(fault);
            }
        }
        self.after_tells();
        self.step_ends();
        if cfg!(debug_assertions) {
            for block in &self.state.blocks {
                if let Err(broken) = block.store.well_formed() {
                    panic!("a store the step left broken: {broken}");
                }
            }
        }
    }

    /// The run ended at `fault`: nothing steps any more (`with_fault`).
    pub(crate) fn fault(&mut self, fault: crate::Fault) {
        for id in self.task_ids() {
            self.end_task(id);
        }
        for waiter in std::mem::take(&mut self.state.awaiting) {
            self.drop_task(waiter.task);
        }
        self.state.choices.clear();
        for aside in std::mem::take(&mut self.state.aside) {
            self.drop_aside(aside);
        }
        self.state.ready.clear();
        self.state.faulted = Some(fault);
    }
}

/// The next state of the order drawn (Steele, Lea and Flood, "Fast
/// splittable pseudorandom number generators", OOPSLA 2014).
fn splitmix(state: u64) -> u64 {
    let mut z = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}
