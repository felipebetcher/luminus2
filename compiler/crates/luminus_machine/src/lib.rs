//! The engine: it runs any listing of rules, and knows no feature.
//!
//! It follows `scratchpad/proof/Machine.v` definition by definition: a task is a
//! rule running, with the frames it returns to; a space (Machine.v's
//! group) is a part of the run with its own layer of the store; a space
//! takes a step of its own only where nothing inside it can move.
//!
//! A task that can step is on a queue; one that cannot waits on the fact
//! it read or told, and a tell of that fact puts it back on the queue
//! (`scratchpad/proof/machine/ALGORITHM.md`, "waking"), as LVars wake a threshold read. What
//! Machine.v finds by looking at everything and this does not yet replace,
//! it finds the same way: the result of every step is the machine's, and
//! `audit` checks the replacements against Machine.v's scans.

#![feature(coroutine_trait)]

mod choosing;
mod ending;
mod freezing;
mod holes;
mod memory;
mod names;
mod reading;
mod spaces;
mod task;
mod tasks;
mod trail;

pub use freezing::Fault;
pub use names::{Binding, CellName, Context, Key, KeyName, NamedPlace, Open, Place, Run};
pub use spaces::{Fact, Failure, SpaceKind, Start};

use luminus_rules::{Answer, Asked, Reason, Refusal, Rules, Runs, Stage, Uses, Verb};
use luminus_structures::{Id, Map, OrderList, Queue, Slots};

use names::Names;
use spaces::Space;
use task::{Bottom, State, Task, Wait};

pub type SpaceId = Id<Space>;

/// How many steps a task takes in a row before the others have a turn.
const QUANTUM: u32 = 256;
pub type TaskId = Id<Task>;

/// What a run did, counted where it is done: what the checker's measure
/// writes (`luminus_checker`, `measure.rs`). No step reads it.
#[derive(Clone, Copy, Default, Debug)]
pub struct Counts {
    /// Questions asked whose rule ran.
    pub rules_run: u64,
    /// Questions asked and answered by a record of the memory.
    pub taken_from_memory: u64,
    /// Questions asked that ran their rule in a round.
    pub rounds: u64,
    /// Rounds started again from what the last one answered.
    pub rounds_again: u64,
    /// Questions asked and answered at once, by a question open on the
    /// asker.
    pub answered_at_once: u64,
}

pub struct Machine<'w, W: Runs + 'w, R: Rules<'w, W>> {
    /// The census of reads (`luminus_structures::census`): the rule each
    /// task's last verb came from.
    yielders: Map<TaskId, &'static str>,
    _census: luminus_structures::census::RunGuard,
    rules: R,
    /// What the rules share.
    world: &'w W,
    frames: R::Frames,
    names: Names,
    tasks: tasks::Tasks,
    /// The tasks in the order of their places (`tasks.rs`).
    by_place: tasks::ByPlace,
    spaces: Slots<Space>,
    /// The entries and exits of the spaces, in order: where each stands.
    order: OrderList,
    /// The spaces whose layer holds each fact: what a read joins.
    holders: Map<Fact, Vec<SpaceId>>,
    /// The spaces that froze each fact read whole, and the facts whose
    /// layer a step changed where one did: what is checked after the step.
    freezers: Map<Fact, Vec<SpaceId>>,
    written: Vec<Fact>,
    /// The views a binding of the step closed a cycle in: checked as it
    /// ends.
    cycles: Vec<SpaceId>,
    /// The fault the run ended at: a write moved a frozen fact.
    fault: Option<Fault>,
    /// Where the tasks that may step are taken in a drawn order, the state
    /// of the draw.
    drawn: Option<Drawn>,
    /// The spaces opened in the order of the source, each with when it was
    /// made; one gone is passed over and dropped where they are read.
    in_order: Vec<(SpaceId, u64)>,
    root: SpaceId,
    /// Each block's answer: a block with one has left.
    verdicts: Vec<(Asked, Answer)>,
    /// What each block's try met: no step reads it.
    failures: Vec<(Key, Failure)>,
    /// Beside each failure, the questions open around the task that met
    /// it; none where no task met it.
    failed_under: Vec<Open>,
    /// Each block's question, and the key its facts are owned by.
    block_keys: Vec<(Asked, Key)>,
    /// The rules of each question type about each kind of subject, in the
    /// order they are tried.
    candidates: luminus_structures::Table<Vec<luminus_rules::Candidate>>,
    dispatches:
        luminus_structures::Map<(std::any::TypeId, Option<std::any::TypeId>), task::Candidates>,
    /// The tasks that may step.
    runnable: Queue<TaskId>,
    /// The tasks blocked on each fact; a block's facts also by the block,
    /// for when it leaves.
    waiting: Map<Fact, Vec<TaskId>>,
    waiting_by_block: Map<Key, Vec<TaskId>>,
    /// The blocks' questions that have answered and wait for the rest of
    /// their work.
    answering: Vec<TaskId>,
    /// The task of each choice, by its number: what is chosen is a copy, so
    /// a choice set aside by a trial is still there to give back.
    choices: Map<u64, Task>,
    choices_made: u64,
    /// How each open trial gives its frame back, where it fails.
    /// The trail of each trial open, by its space.
    trails: Map<SpaceId, trail::Trail>,
    /// How many tasks were made: each is born with the count.
    tasks_born: u64,
    memory: memory::Memory,
    /// The spaces each hole was made in (`made_in`),
    /// each block's try, and each block's space: an index of what the
    /// spaces hold (`made`, their kinds).
    makers: Map<luminus_rules::Cell, Vec<SpaceId>>,
    /// The two values of each equation posted, by the key it is posted
    /// at, and the equations posted of each value: what the equations a
    /// space sees hold equal (`settled_value`).
    equations: Map<Key, (luminus_rules::ValueId, luminus_rules::ValueId)>,
    equated_by: Map<luminus_rules::ValueId, Vec<Key>>,
    /// The holes each pair of values was met at, the pair in the
    /// language's order: where a refusal of its equation stands.
    met_at: Map<(luminus_rules::ValueId, luminus_rules::ValueId), Vec<luminus_rules::Cell>>,
    /// The reads of every value of a class posted, and the runs taken up
    /// (`reading.rs`).
    readers: reading::Readers,
    /// The first two runs the order of runs found equal (`order_of_runs`).
    tie: std::cell::Cell<Option<(Key, Key)>>,
    /// The spaces whose count of active tasks came to zero, as it came:
    /// one counted again since is passed over where they are read.
    /// The spaces that may be stable, by their entries.
    stable: luminus_structures::LabelSet<SpaceId>,
    tries: Map<Key, SpaceId>,
    block_spaces: Map<Key, SpaceId>,
    /// How many spaces were made: each is born with the count.
    born: u64,
    steps: u64,
    counts: Counts,
}

/// The draw of an order from a seed. Xorshift's one bad state is zero, so
/// the state is the seed with its lowest bit set, and an even seed draws
/// the mirror of what the odd seed after it draws: each seed is one pair
/// of the two, an odd seed's order is the xorshift of the seed itself.
#[derive(Clone, Copy, Debug)]
struct Drawn {
    state: u64,
    mirrored: bool,
}

impl Drawn {
    fn of(seed: u64) -> Drawn {
        Drawn {
            state: seed | 1,
            mirrored: seed & 1 == 0,
        }
    }
}

/// The next step in the order of the source: of the task at the earliest
/// place that may step, where it is queued and its place; held where an
/// earlier task of its space, at `held`, waits on facts made outside it.
enum InOrder {
    Next(usize, Place),
    Held {
        index: usize,
        held: Place,
        place: Place,
    },
}

/// How a run ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ending {
    /// No step is left.
    Done,
    /// The limit of steps was reached: nothing is answered for it.
    Stopped,
    /// A write moved a fact read whole after a space froze it: a fault of
    /// the rules (`Machine::fault`).
    Faulted,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// The conductor (Machine.v `conductor`): each block's question asked
    /// once, in the order given, by a task in a space of the block's own,
    /// with the rules run in `world`.
    pub fn conduct(rules: R, world: &'w W, blocks: &[Asked]) -> Self {
        let mut names = Names::new();
        let mut spaces = Slots::new();
        let (mut order, enter) = OrderList::new();
        let exit = order.insert_after(enter);
        let root_labels = crate::spaces::Labels { enter, exit };
        let root = spaces.insert(Space::new(
            Place::EMPTY,
            None,
            SpaceKind::Root,
            root_labels,
            crate::spaces::Nearest::NONE,
        ));
        let mut tasks = Slots::new();
        let block_keys = blocks
            .iter()
            .map(|block| (*block, names.key(*block, None)))
            .collect();
        for (index, block) in blocks.iter().enumerate() {
            let place = names.place(&[index as u32]);
            let enter = order.insert_before(root_labels.exit);
            let exit = order.insert_after(enter);
            let labels = crate::spaces::Labels { enter, exit };
            let space = spaces.insert(Space::new(
                place,
                Some(root),
                SpaceKind::Block(*block),
                labels,
                crate::spaces::Nearest::NONE,
            ));
            let context = Context {
                scope: None,
                forces: None,
                open: Open::NONE,
                place,
                stage: Stage::PROPAGATION,
                run: None,
            };
            tasks.insert(Task::asking(
                Verb::Ask(luminus_rules::Asking::Ruled(*block, Uses::NONE)),
                Bottom::Block(*block),
                context,
                space,
            ));
        }
        let mut machine = Machine {
            yielders: Map::new(),
            _census: luminus_structures::census::RunGuard::begin(),
            rules,
            world,
            frames: R::Frames::default(),
            names,
            tasks: tasks::Tasks::of(tasks),
            by_place: tasks::ByPlace::default(),
            spaces,
            order,
            holders: Map::new(),
            freezers: Map::new(),
            written: Vec::new(),
            cycles: Vec::new(),
            fault: None,
            drawn: None,
            in_order: Vec::new(),
            root,
            verdicts: Vec::new(),
            failures: Vec::new(),
            failed_under: Vec::new(),
            block_keys,
            candidates: luminus_structures::Table::new(),
            dispatches: luminus_structures::Map::new(),
            runnable: Queue::new(),
            waiting: Map::new(),
            waiting_by_block: Map::new(),
            answering: Vec::new(),
            choices: Map::new(),
            choices_made: 0,
            trails: Map::new(),
            tasks_born: 0,
            memory: memory::Memory::new(),
            makers: Map::new(),
            equations: Map::new(),
            equated_by: Map::new(),
            met_at: Map::new(),
            readers: reading::Readers::default(),
            tie: std::cell::Cell::new(None),
            stable: luminus_structures::LabelSet::new(),
            tries: Map::new(),
            block_spaces: Map::new(),
            born: 0,
            steps: 0,
            counts: Counts::default(),
        };
        let ids: Vec<TaskId> = machine.tasks.ids().collect();
        for id in ids {
            machine.ready(id);
        }
        let spaces: Vec<SpaceId> = machine.spaces.ids().collect();
        for space in spaces.iter().copied() {
            machine.mark_stable(space);
        }
        for space in spaces {
            machine.index_space(space);
        }
        machine
    }

    /// What is checked as a step ends: a cycle in a view fails its space
    /// (Machine.v `step_ends`), each read of a class the step moved is
    /// taken up at its values (`taken_up`), and a frozen fact that moved is
    /// the fault.
    fn step_ends(&mut self) {
        self.refute_cycles();
        self.take_up_readers();
        self.check_frozen();
    }

    /// Takes steps until none is left, or `limit` steps were taken.
    pub fn run(&mut self, limit: u64) -> Ending {
        self.run_checking(limit, |_| Ok(()))
            .expect("nothing is checked")
    }

    /// `run`, with `check` after every step: what a test audits.
    pub fn run_checking(
        &mut self,
        limit: u64,
        check: impl Fn(&Self) -> Result<(), String>,
    ) -> Result<Ending, String> {
        loop {
            if self.fault.is_some() {
                return Ok(Ending::Faulted);
            }
            if self.steps >= limit {
                return Ok(Ending::Stopped);
            }
            let stepped = match self.earliest_in_order() {
                Some(InOrder::Next(index, place)) => {
                    self.step_space_before(place) || {
                        let id = self.runnable.take(index).expect("a task queued");
                        self.take_up(id)
                    }
                }
                // Work outside goes first, which may tell the fact the
                // earliest task waits on; where none is left, the task
                // after it steps.
                Some(InOrder::Held { index, held, place }) => {
                    self.step_space_before(held)
                        || match self.next_runnable_outside_order() {
                            Some(id) => self.take_up(id),
                            None => {
                                self.step_space_with_none_queued()
                                    || self.step_space_before(place)
                                    || {
                                        let id = self.runnable.take(index).expect("a task queued");
                                        self.take_up(id)
                                    }
                            }
                        }
                }
                None => match self.next_runnable() {
                    Some(id) => self.take_up(id),
                    None => self.step_any_space(None),
                },
            };
            if !stepped && self.runnable.is_empty() {
                return Ok(Ending::Done);
            }
            check(self)?;
        }
    }

    /// The tasks that may step are taken in an order drawn from `seed`, one
    /// step at a time, in place of first in, first out. Machine.v's `run`
    /// takes any step enabled, and every order ends alike: a test runs a
    /// program in many.
    pub fn draw_order(&mut self, seed: u64) {
        self.drawn = Some(Drawn::of(seed));
    }

    fn next_runnable(&mut self) -> Option<TaskId> {
        if self.drawn.is_none() {
            return self.runnable.pop();
        }
        if self.runnable.is_empty() {
            return None;
        }
        let index = self.draw(self.runnable.len() as u64)? as usize;
        self.runnable.take(index)
    }

    /// Of the tasks that may step inside a space opened in the order of
    /// the source, the one at the earliest place: where it is queued, and
    /// its place. It is held where an earlier task of its space waits on
    /// facts made outside the space: no task of the space tells them before
    /// the space is kept, so the wait ends by work outside, or the space is
    /// stuck as a whole, and no later task meets a conflict first. Time:
    /// O(the tasks queued · the depth of a place, and the tasks inside each
    /// such space), where one is open; O(1) where none is.
    fn earliest_in_order(&mut self) -> Option<InOrder> {
        if self.in_order.is_empty() {
            return None;
        }
        let live: Vec<(SpaceId, u64)> = self
            .in_order
            .iter()
            .copied()
            .filter(|(space, born)| self.spaces.get(*space).is_some_and(|it| it.born == *born))
            .collect();
        self.in_order = live;
        let written = self.tasks.take_written();
        let mut by_place = std::mem::take(&mut self.by_place);
        by_place.take_up(written, &self.tasks, &self.names, &|a, b| {
            self.earlier(a, b)
        });
        self.by_place = by_place;
        let held: Vec<(SpaceId, Place)> = self
            .in_order
            .iter()
            .filter_map(|(space, _)| Some((*space, self.held_from(*space)?)))
            .collect();
        let mut earliest: Option<(usize, Place)> = None;
        let mut earliest_held: Option<(usize, Place, Place)> = None;
        for (index, id) in self.runnable.iter().enumerate() {
            let Some(task) = self.tasks.get(*id) else {
                continue;
            };
            let place = task.context.place;
            if !self.stands_in_order(task.space) {
                continue;
            }
            let holder = held.iter().find(|(space, from)| {
                self.within(task.space, *space) && !self.earlier(place, *from)
            });
            match holder {
                None => {
                    if earliest.is_none_or(|(_, before)| self.earlier(place, before)) {
                        earliest = Some((index, place));
                    }
                }
                Some((_, from)) => {
                    if earliest_held.is_none_or(|(_, _, before)| self.earlier(place, before)) {
                        earliest_held = Some((index, *from, place));
                    }
                }
            }
        }
        match (earliest, earliest_held) {
            (Some((index, place)), _) => Some(InOrder::Next(index, place)),
            (None, Some((index, held, place))) => Some(InOrder::Held { index, held, place }),
            (None, None) => None,
        }
    }

    /// Where the earliest task inside `ordered`, a space opened in the
    /// order of the source, waits on facts all made outside it: its place.
    /// The tasks are read in the order of their places, as of the last
    /// `take_up` (`tasks.rs`).
    fn held_from(&self, ordered: SpaceId) -> Option<Place> {
        let earliest = self
            .by_place
            .first(|id| self.within(self.task(id).space, ordered))?;
        self.waits(earliest)?;
        let facts = self.wait_facts(earliest);
        (!facts.is_empty() && facts.iter().all(|fact| !self.made_inside(ordered, *fact)))
            .then(|| self.task(earliest).context.place)
    }

    /// A task that may step and stands in no space opened in the order of
    /// the source, where one is queued.
    fn next_runnable_outside_order(&mut self) -> Option<TaskId> {
        let index = self.runnable.iter().position(|id| {
            self.tasks
                .get(*id)
                .is_some_and(|task| !self.stands_in_order(task.space))
        })?;
        self.runnable.take(index)
    }

    /// A step of a settled space around no task on the queue: tasks held
    /// in the order of the source are on it, and the count of what is
    /// active leaves out what may step.
    fn step_space_with_none_queued(&mut self) -> bool {
        let queued = self.queued_spaces();
        self.step_any_space(Some(&queued))
    }

    /// The space of each task on the queue.
    fn queued_spaces(&self) -> Vec<SpaceId> {
        self.runnable
            .iter()
            .filter_map(|id| Some(self.tasks.get(*id)?.space))
            .collect()
    }

    /// In the order of the source, the step of a space inside a space
    /// opened in that order, at a place before `before`, the earliest of
    /// those that may step (Machine.v's `pick`, of a group's step): a round
    /// takes up its answer there before the steps after the question.
    /// Time: O(the spaces inside · the spaces inside each · the tasks on
    /// the queue), paid only where such a space is open.
    fn step_space_before(&mut self, before: Place) -> bool {
        let mut earliest: Option<(SpaceId, Place)> = None;
        for (ordered, _) in self.in_order.clone() {
            for space in self.subtree(ordered) {
                let name = self.space(space).name;
                if self.earlier(name, before)
                    && earliest.is_none_or(|(_, first)| self.earlier(name, first))
                    && self.may_step_beside_queue(space)
                {
                    earliest = Some((space, name));
                }
            }
        }
        let Some((space, _)) = earliest else {
            return false;
        };
        if !self.take_space_step(space) {
            return false;
        }
        self.steps += 1;
        self.step_ends();
        true
    }

    /// Whether the task stands inside a space opened in the order of the
    /// source.
    fn steps_in_order(&self, id: TaskId) -> bool {
        !self.in_order.is_empty() && self.stands_in_order(self.task(id).space)
    }

    /// A space opened in `order`.
    pub(crate) fn opened_in(&mut self, space: SpaceId, order: luminus_rules::Order) {
        if order == luminus_rules::Order::Source {
            self.in_order.push((space, self.space(space).born));
        }
    }

    /// Whether `space` was opened in the order of the source.
    pub(crate) fn opened_in_order(&self, space: SpaceId) -> bool {
        let born = self.space(space).born;
        self.in_order.contains(&(space, born))
    }

    /// The innermost space opened in the order of the source that `space`
    /// is inside, or is.
    pub(crate) fn ordered_around(&self, space: SpaceId) -> Option<SpaceId> {
        self.in_order
            .iter()
            .filter(|(ordered, born)| {
                self.spaces.get(*ordered).is_some_and(|it| it.born == *born)
                    && self.within(space, *ordered)
            })
            .map(|(ordered, _)| *ordered)
            .reduce(|outer, inner| {
                if self.within(inner, outer) {
                    inner
                } else {
                    outer
                }
            })
    }

    /// Whether `space` is inside a space opened in the order of the source.
    pub(crate) fn stands_in_order(&self, space: SpaceId) -> bool {
        self.in_order.iter().any(|(ordered, born)| {
            self.spaces.get(*ordered).is_some_and(|it| it.born == *born)
                && self.within(space, *ordered)
        })
    }

    /// A number below `count` drawn from the order's seed, where the order
    /// is drawn.
    pub(crate) fn draw(&mut self, count: u64) -> Option<u64> {
        let drawn = self.drawn.as_mut()?;
        let state = &mut drawn.state;
        // xorshift64 (Marsaglia, 2003).
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        let number = *state % count;
        Some(match drawn.mirrored {
            false => number,
            true => count - 1 - number,
        })
    }

    /// A task off the queue steps while it can, up to `QUANTUM` steps, and
    /// then waits on what it cannot go on without; true where it stepped.
    /// A task that goes on is stepped in place, so an ask and its answer do
    /// not pass through the queue. Where it stops, the spaces it counts as
    /// active in are counted again.
    fn take_up(&mut self, id: TaskId) -> bool {
        let Some(task) = self.tasks.get_mut(id) else {
            return true;
        };
        task.queued = false;
        let quantum = if self.drawn.is_some() { 1 } else { QUANTUM };
        let mut taken = 0;
        loop {
            match self.waits(id) {
                None if taken == quantum || self.fault.is_some() => break,
                // In the order of the source the next step is chosen anew
                // after each.
                None if taken > 0 && self.steps_in_order(id) => break,
                None => {
                    self.steps += 1;
                    taken += 1;
                    self.step(id);
                    self.step_ends();
                    match self.tasks.get(id) {
                        None => return true,
                        Some(task) if matches!(task.state, State::Waiting(_)) => {
                            if self.set_apart(id) {
                                continue;
                            }
                            break;
                        }
                        Some(_) => continue,
                    }
                }
                // A requirement running in place that cannot go on moves
                // to a task of its own, and its requirer goes on.
                Some(_) if self.set_apart(id) => continue,
                // A task that waits on several holes is woken by a binding
                // of any.
                Some(Wait::Fact(_)) => {
                    for fact in self.wait_facts(id) {
                        self.waiting.entry(fact).or_default().push(id);
                        if let Fact::Owned { block, .. } = fact {
                            self.waiting_by_block.entry(block).or_default().push(id);
                        }
                    }
                    break;
                }
                Some(Wait::Answering) => {
                    self.answering.push(id);
                    break;
                }
                Some(Wait::Waiter | Wait::Opener) => break,
            }
        }
        if let Some(task) = self.tasks.get(id)
            && !task.queued
            && self.waits(id).is_none()
            && !matches!(task.state, State::Waiting(_))
        {
            self.ready(id);
        }
        self.recount(id);
        true
    }

    /// The task may step: it goes on the queue. What it waited on may have
    /// changed under it (a fact told, its maker moved, its block left), so
    /// it is counted anew when it is next taken up.
    pub(crate) fn ready(&mut self, id: TaskId) {
        let Some(task) = self.tasks.get_mut(id) else {
            return;
        };
        task.counted_for = None;
        if !task.queued {
            task.queued = true;
            self.runnable.push(id);
        }
    }

    /// The task leaves the queue, where it is on it: a task that goes takes
    /// its place on the queue with it, so the queue names live tasks only.
    pub(crate) fn unqueue(&mut self, id: TaskId) {
        if self.tasks.get(id).is_some_and(|task| task.queued) {
            let at = self
                .runnable
                .iter()
                .position(|queued| *queued == id)
                .expect("a queued task is on the queue");
            self.runnable.take(at);
            self.task_mut(id).queued = false;
        }
    }

    /// A fact changed: the tasks blocked on it look again.
    pub(crate) fn wake(&mut self, fact: Fact) {
        for id in self.waiting.remove(&fact).unwrap_or_default() {
            self.ready(id);
        }
    }

    /// A block left: the tasks blocked on its facts look again.
    pub(crate) fn wake_block(&mut self, block: Key) {
        for id in self.waiting_by_block.remove(&block).unwrap_or_default() {
            self.ready(id);
        }
    }

    /// Something of a block ended, or a trial: an answer waiting for the
    /// rest of its work, or to be back in its group, looks again.
    pub(crate) fn wake_answering(&mut self) {
        for id in std::mem::take(&mut self.answering) {
            self.ready(id);
        }
    }

    /// A step of a settled space: only a stable space may have one, and the
    /// innermost first (Machine.v `settled`). The spaces that may be stable
    /// are walked from the latest entry down, so a space comes after every
    /// space inside it, and the first that has a step takes it: no space
    /// inside it is stable with one. A space found no longer stable leaves
    /// the set. A space around one of `queued`, the spaces of tasks that
    /// may step, is passed over.
    fn step_any_space(&mut self, queued: Option<&[SpaceId]>) -> bool {
        let mut at = self.stable.last();
        while let Some((label, id)) = at {
            at = self.stable.before(&self.order, label);
            let live = self
                .spaces
                .get(id)
                .is_some_and(|space| space.labels.enter == label && space.active == 0);
            if !live || id == self.root {
                if id != self.root {
                    self.stable.remove(&self.order, label);
                }
                continue;
            }
            if queued.is_some_and(|queued| queued.iter().any(|inner| self.within(*inner, id))) {
                continue;
            }
            if self.step_space(id) {
                self.steps += 1;
                self.step_ends();
                return true;
            }
        }
        false
    }

    /// The replacements against Machine.v's scans: no task that can step
    /// is off the queue; the index of makers is what the spaces hold; and,
    /// where the queue is empty, a space with no active task is stable.
    pub fn audit(&self) -> Result<(), String> {
        self.readers_by_scan()?;
        if let Some((one, other)) = self.tie.get() {
            return Err(format!(
                "the order of runs finds {one:?} and {other:?} equal: {:?} and {:?}",
                self.key_name(one).question,
                self.key_name(other).question
            ));
        }
        // Every task stands at a place of its own, and no two holes of a
        // space were first made in it at one place: the order of the
        // source, and which of two holes is bound to the other, is then a
        // function of what the machine holds.
        let mut places: Map<Vec<u32>, TaskId> = Map::new();
        for id in self.tasks.ids() {
            let steps = self.names.steps(self.task(id).context.place);
            if let Some(other) = places.insert(steps.clone(), id) {
                return Err(format!(
                    "tasks {other:?} and {id:?} stand at one place {steps:?}"
                ));
            }
        }
        for space in self.spaces.ids() {
            let mut made_at: Map<Vec<u32>, luminus_rules::Cell> = Map::new();
            for (cell, at) in self.space(space).made_at.iter() {
                let steps = self.names.steps(*at);
                if let Some(other) = made_at.insert(steps.clone(), *cell) {
                    return Err(format!(
                        "holes {other:?} and {cell:?} were first made in {space:?} at one place {steps:?}"
                    ));
                }
            }
        }
        // Where each space stands, by its labels, against the walk of the
        // spaces around.
        let spaces: Vec<SpaceId> = self.spaces.ids().collect();
        for inner in &spaces {
            for outer in &spaces {
                if self.within(*inner, *outer) != self.within_by_walk(*inner, *outer) {
                    return Err(format!(
                        "space {inner:?} inside {outer:?}: the labels say {}",
                        self.within(*inner, *outer)
                    ));
                }
            }
        }
        // The nearest spaces of each kind, against the walk.
        for space in &spaces {
            if self.frame_of(*space) != self.frame_of_by_walk(*space)
                || self.attempt_of(*space) != self.attempt_of_by_walk(*space)
                || self.round_around(*space) != self.round_around_by_walk(*space)
                || self.trial_around(*space) != self.trial_around_by_walk(*space)
            {
                return Err(format!(
                    "space {space:?} names {:?}, and the walk finds frame {:?}, attempt {:?}, round {:?}, trial {:?}",
                    self.space(*space).nearest,
                    self.frame_of_by_walk(*space),
                    self.attempt_of_by_walk(*space),
                    self.round_around_by_walk(*space),
                    self.trial_around_by_walk(*space),
                ));
            }
        }
        // The holders of each fact are the spaces whose layer holds it, and a
        // read through them is the read through the spaces around.
        for space in &spaces {
            for (fact, _) in self.space(*space).layer.entries() {
                if !self
                    .holders
                    .get(&fact)
                    .is_some_and(|holders| holders.contains(space))
                {
                    return Err(format!(
                        "space {space:?} holds {fact:?} and is no holder of it"
                    ));
                }
            }
        }
        for (fact, holders) in self.holders.iter() {
            for holder in holders {
                if self
                    .spaces
                    .get(*holder)
                    .is_none_or(|space| space.layer.get(*fact).is_none())
                {
                    return Err(format!(
                        "{holder:?} is a holder of {fact:?} and holds none of it"
                    ));
                }
            }
            // A hole's bindings are not joined: each view reads the
            // innermost (`holes.rs`).
            if matches!(fact, Fact::Made(_)) {
                continue;
            }
            for space in &spaces {
                if self.held_upto_round(*space, *fact)
                    != self.held_in(&self.upto_round_by_walk(*space), *fact)
                {
                    return Err(format!(
                        "{fact:?} judged in {space:?}: by its holders and by the walk differ"
                    ));
                }
                if !self.reads_join(*space, *fact) {
                    return Err(format!(
                        "{fact:?} read in {space:?}: the layers it sees do not join"
                    ));
                }
                if self.held(*space, *fact) != self.held_by_walk(*space, *fact) {
                    return Err(format!(
                        "{fact:?} read in {space:?}: by its holders {:?}, by the walk {:?}",
                        self.held(*space, *fact),
                        self.held_by_walk(*space, *fact)
                    ));
                }
            }
        }
        for id in self.tasks.ids() {
            // A requirement in place that cannot go on has moved out.
            let task = self.task(id);
            if !task.queued
                && task
                    .openings
                    .iter()
                    .any(|opening| matches!(opening, task::Opening::Requirement { .. }))
            {
                return Err(format!(
                    "task {id:?} waits with a requirement running in place"
                ));
            }
        }
        for space in self.spaces.ids() {
            if self.space(space).script != self.script_by_scan(space) {
                return Err(format!(
                    "space {space:?} keeps the script {:?}, and its layer says {:?}",
                    self.space(space).script,
                    self.script_by_scan(space)
                ));
            }
        }
        if self.runnable.is_empty() {
            for space in self.spaces.ids() {
                if space != self.root
                    && self.space(space).active == 0
                    && !self
                        .stable
                        .contains(&self.order, self.space(space).labels.enter)
                {
                    return Err(format!(
                        "stable space {space:?} is not among the stable spaces"
                    ));
                }
            }
        }
        // What the count says beside the queue is what the scan says.
        for space in self.spaces.ids() {
            if self.stable_beside_queue(space) != self.stable_by_scan(space) {
                return Err(format!(
                    "space {space:?} counts {} active tasks beside the queue, and is stable: {}",
                    self.space(space).active,
                    self.stable_by_scan(space)
                ));
            }
        }
        let mut holes = 0;
        for space in self.spaces.ids() {
            for cell in &self.space(space).made {
                holes += 1;
                if !self.makers_of(*cell).contains(&space) {
                    return Err(format!(
                        "the index has hole {cell:?} made elsewhere than {space:?}"
                    ));
                }
                if self
                    .space(space)
                    .made
                    .iter()
                    .filter(|made| *made == cell)
                    .count()
                    > 1
                {
                    return Err(format!("hole {cell:?} is listed twice in {space:?}"));
                }
            }
            match self.space(space).kind {
                SpaceKind::Try(block) if self.tries.get(&block) != Some(&space) => {
                    return Err(format!("the index misses try {space:?}"));
                }
                SpaceKind::Block(question)
                    if self.block_spaces.get(&self.block_key_of(question)) != Some(&space) =>
                {
                    return Err(format!("the index misses block {space:?}"));
                }
                _ => {}
            }
        }
        // No view holds a cycle as a step ends: the search at each binding
        // against the scan of every view.
        for space in &spaces {
            if let Some((hole, value)) = self.cycle_in(*space) {
                return Err(format!(
                    "space {space:?} sees a cycle through {hole:?} = {value:?}"
                ));
            }
        }
        let indexed: usize = self.makers.values().map(Vec::len).sum();
        if holes != indexed {
            return Err(format!(
                "the index holds {indexed} holes, the spaces {holes}"
            ));
        }
        // The queue names each task on it once, and only a live one that
        // knows it is queued.
        let mut queued = luminus_structures::Set::new();
        for id in self.runnable.iter() {
            if !self.tasks.get(*id).is_some_and(|task| task.queued) {
                return Err(format!("the queue names {id:?}, which is no task on it"));
            }
            if !queued.insert(*id) {
                return Err(format!("the queue names {id:?} twice"));
            }
        }
        for id in self.tasks.ids() {
            if self.task(id).queued && !queued.contains(&id) {
                return Err(format!("task {id:?} is queued and not on the queue"));
            }
        }
        for id in self.tasks.ids() {
            let task = self.task(id);
            if !task.queued && !matches!(task.state, State::Waiting(_)) && self.waits(id).is_none()
            {
                return Err(format!("task {id:?} can step and is not on the queue"));
            }
        }
        self.audit_freezing()
    }

    // ------------------------------------------------------------ what a test reads

    /// How many steps were taken.
    pub fn steps_taken(&self) -> u64 {
        self.steps
    }

    /// What the run did, counted.
    /// What the maker of `hole` said it is, read off its name.
    pub fn description(&self, hole: luminus_rules::Cell) -> luminus_rules::ValueId {
        self.names.description(hole)
    }

    /// Whether place `a` comes before `b` in the text, two runs by the
    /// language's order of their values (`order_of_runs`).
    pub(crate) fn earlier(&self, a: Place, b: Place) -> bool {
        self.names
            .earlier(a, b, &|one, other| self.order_of_runs(one, other))
    }

    /// The language's order of two runs, each on the view it is posted on,
    /// a hole read by what its maker said it is. Where it finds two runs
    /// equal, the first two are noted, and the audit refuses them: a place
    /// of a run then follows the order of the steps. A run of no kind the
    /// language performs, the pair of a language with no equation, stands
    /// at one place with every other.
    fn order_of_runs(&self, one: Key, other: Key) -> std::cmp::Ordering {
        if one == other {
            return std::cmp::Ordering::Equal;
        }
        let order = match self.order_of_taken(one, other) {
            Some(order) => Some(order),
            None => self.language_order_of_runs(one, other),
        };
        if order.is_some_and(|order| order.is_eq()) && self.tie.get().is_none() {
            self.tie.set(Some((one, other)));
        }
        order.unwrap_or(std::cmp::Ordering::Equal)
    }

    /// The order of runs the language gives, where it performs both kinds.
    fn language_order_of_runs(&self, one: Key, other: Key) -> Option<std::cmp::Ordering> {
        let view = |key: Key| -> Vec<luminus_rules::ViewBinding> {
            self.key_view(key)
                .into_iter()
                .map(|binding| luminus_rules::ViewBinding {
                    kind: binding.kind,
                    value: binding.value,
                    known: binding.known,
                })
                .collect()
        };
        let (first, second) = (view(one), view(other));
        let described = |hole| self.description(hole);
        self.rules.order_of_runs(
            (
                luminus_rules::ActionOnView {
                    action: self.key_name(one).question,
                    view: &first,
                },
                luminus_rules::ActionOnView {
                    action: self.key_name(other).question,
                    view: &second,
                },
            ),
            self.world,
            &described,
        )
    }

    pub fn counts(&self) -> Counts {
        self.counts
    }

    /// The block's verdict, where it has left.
    pub fn verdict(&self, block: Asked) -> Option<Answer> {
        self.verdicts
            .iter()
            .find(|(asked, _)| *asked == block)
            .map(|(_, answer)| *answer)
    }

    /// What Root holds of each fact.
    pub fn root_facts(&self) -> Vec<(Fact, luminus_rules::ValueId)> {
        self.spaces
            .get(self.root)
            .expect("Root stands")
            .layer
            .entries()
    }

    pub fn failures(&self) -> &[(Key, Failure)] {
        &self.failures
    }

    /// The questions and actions open around the task that met the failure
    /// at `index` of `failures`, innermost first, out to its block's: each
    /// a rule of the task works for, then the one its asker works for.
    /// None where no task met it, as where a kept space's join refused.
    pub fn failed_under(&self, index: usize) -> impl Iterator<Item = Asked> + '_ {
        self.names
            .asked_under(self.failed_under[index])
            .map(|key| self.names.key_name(key).question)
    }

    /// Failures logged before every other: what a space refused as stuck
    /// waited on.
    pub(crate) fn log_failures_first(&mut self, first: Vec<(Key, Failure, Open)>) {
        let (failures, under): (Vec<_>, Vec<_>) = first
            .into_iter()
            .map(|(block, failure, under)| ((block, failure), under))
            .unzip();
        self.failures.splice(0..0, failures);
        self.failed_under.splice(0..0, under);
    }

    /// A failure logged under `block`, met by a task with the questions
    /// `under` open around it.
    pub(crate) fn log_failure(&mut self, block: Key, failure: Failure, under: Open) {
        self.failures.push((block, failure));
        self.failed_under.push(under);
    }

    pub fn key_name(&self, key: Key) -> &KeyName {
        self.names.key_name(key)
    }

    /// The bindings of a key's view, outermost first.
    pub fn key_view(&self, key: Key) -> Vec<Binding> {
        self.names.bindings(self.names.key_name(key).view)
    }

    pub fn cell_name(&self, cell: luminus_rules::Cell) -> CellName {
        self.names.cell_name(cell)
    }

    pub fn steps(&self, place: Place) -> Vec<u32> {
        self.names.steps(place)
    }

    /// The steps of a hole's place, innermost first.
    pub fn named_steps(&self, place: NamedPlace) -> Vec<u32> {
        self.names.named_steps(place)
    }

    /// The key a conducted block's facts are owned by: its question with
    /// no view.
    pub fn block_key_of(&self, block: Asked) -> Key {
        self.block_keys
            .iter()
            .find(|(asked, _)| *asked == block)
            .map(|(_, key)| *key)
            .expect("a block that was conducted")
    }

    fn refused(reason: Reason) -> Answer {
        Err(Refusal::Reason(reason))
    }
}
