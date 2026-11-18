//! The engine: it runs any listing of rules, and knows no feature.
//!
//! It follows `../../../Machine.v` definition by definition: a task is a
//! rule running, with the frames it returns to; a space (Machine.v's
//! group) is a part of the run with its own layer of the store; a space
//! takes a step of its own only where nothing inside it can move. What
//! Machine.v finds by looking at everything, this finds the same way, for
//! now: the result of every step is the machine's.

#![feature(coroutine_trait)]

mod choosing;
mod ending;
mod names;
mod spaces;
mod task;

pub use names::{Binding, CellName, Context, Key, KeyName, Place};
pub use spaces::{Fact, Failure, SpaceKind};

use rules::{Answer, Asked, Reason, Refusal, Rules, Stage, Uses, Verb};
use structures::{Id, Slots};

use names::Names;
use spaces::Space;
use task::{Bottom, Task};

pub type SpaceId = Id<Space>;
pub type TaskId = Id<Task>;

pub struct Machine<R: Rules> {
    rules: R,
    frames: R::Frames,
    names: Names,
    tasks: Slots<Task>,
    spaces: Slots<Space>,
    root: SpaceId,
    /// Each block's answer: a block with one has left.
    verdicts: Vec<(Asked, Answer)>,
    /// What each block's try met: no step reads it.
    failures: Vec<(Key, Failure)>,
    /// Each block's question, and the key its facts are owned by.
    block_keys: Vec<(Asked, Key)>,
    steps: u64,
}

/// How a run ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ending {
    /// No step is left.
    Done,
    /// The limit of steps was reached: nothing is answered for it.
    Stopped,
}

impl<R: Rules> Machine<R> {
    /// The conductor (Machine.v `conductor`): each block's question asked
    /// once, in the order given, by a task in a space of the block's own.
    pub fn conduct(rules: R, blocks: &[Asked]) -> Self {
        let mut names = Names::new();
        let mut spaces = Slots::new();
        let root = spaces.insert(Space::new(None, None, SpaceKind::Root));
        let mut tasks = Slots::new();
        let block_keys = blocks
            .iter()
            .map(|block| (*block, names.key(*block, Vec::new())))
            .collect();
        for (index, block) in blocks.iter().enumerate() {
            let place = names.place(&[index as u32]);
            let space = spaces.insert(Space::new(place, Some(root), SpaceKind::Block(*block)));
            let context = Context {
                scope: None,
                forces: None,
                open: None,
                place,
                stage: Stage::PROPAGATION,
            };
            tasks.insert(Task::asking(
                Verb::Ask(rules::Asking::Ruled(*block, Uses::NONE)),
                Bottom::Block(*block),
                context,
                space,
            ));
        }
        Machine {
            rules,
            frames: R::Frames::default(),
            names,
            tasks,
            spaces,
            root,
            verdicts: Vec::new(),
            failures: Vec::new(),
            block_keys,
            steps: 0,
        }
    }

    /// Takes steps until none is left, or `limit` steps were taken.
    pub fn run(&mut self, limit: u64) -> Ending {
        loop {
            if self.steps >= limit {
                return Ending::Stopped;
            }
            self.steps += 1;
            if self.step_any_task() || self.step_any_space() {
                continue;
            }
            return Ending::Done;
        }
    }

    fn step_any_task(&mut self) -> bool {
        let ids: Vec<TaskId> = self.task_ids();
        for id in ids {
            if self.tasks.get(id).is_some() && self.waits(id).is_none() {
                self.step(id);
                return true;
            }
        }
        false
    }

    fn step_any_space(&mut self) -> bool {
        let ids: Vec<SpaceId> = self.space_ids();
        for id in ids {
            if id != self.root && self.spaces.get(id).is_some() && self.step_space(id) {
                return true;
            }
        }
        false
    }

    fn task_ids(&self) -> Vec<TaskId> {
        self.tasks.ids().collect()
    }

    fn space_ids(&self) -> Vec<SpaceId> {
        self.spaces.ids().collect()
    }

    // ------------------------------------------------------------ what a test reads

    /// The block's verdict, where it has left.
    pub fn verdict(&self, block: Asked) -> Option<Answer> {
        self.verdicts
            .iter()
            .find(|(asked, _)| *asked == block)
            .map(|(_, answer)| *answer)
    }

    /// What Root holds of each fact.
    pub fn root_facts(&self) -> Vec<(Fact, rules::ValueId)> {
        self.spaces
            .get(self.root)
            .expect("Root stands")
            .layer
            .entries()
    }

    pub fn failures(&self) -> &[(Key, Failure)] {
        &self.failures
    }

    pub fn key_name(&self, key: Key) -> &KeyName {
        self.names.key_name(key)
    }

    pub fn cell_name(&self, cell: rules::Cell) -> CellName {
        self.names.cell_name(cell)
    }

    pub fn steps(&self, place: Place) -> Vec<u32> {
        self.names.steps(place)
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
