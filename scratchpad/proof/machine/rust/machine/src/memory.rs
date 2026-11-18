//! The memory over the machine (README, "The memory over the machine"):
//! an answer is kept with what its run depended on, and taken again where
//! the same question is asked and each of those still holds.
//!
//! For now a run is kept only where it made no requirement, opened no
//! attempt or trial, made no cell and ran no round: then its answer is the
//! whole of what it did, and the record is what it read, what it told and
//! which open questions it was answered from. A record holds:
//! - each fact read (`AtLeast`, `Final`), with the space read through, and
//!   when that space was made: a read that answered answers alike from a
//!   space whose chain holds that one, while it stands, as the store only
//!   grows along a chain;
//! - each context in force read, with what it found;
//! - each question asked whose key was open, with what it assumed;
//! - each tell, done again by the machine's tell where the record is taken.
//!
//! The readings of the view (its depth, its types and values) are fixed
//! by the key, which holds the view.
//!
//! Time: a record is checked in O(what it holds, times the depth of the
//! spaces read through), and taken in O(its tells).

use rules::{Answer, Asked, Rules, ValueId};
use structures::Map;

use crate::names::Key;
use crate::spaces::Fact;
use crate::{Machine, SpaceId, TaskId};

/// What a run has depended on and done so far.
#[derive(Clone, Default)]
pub struct Recording {
    reads: Vec<(Fact, SpaceId, u64)>,
    forces: Vec<(u32, Option<ValueId>)>,
    open: Vec<(Key, Option<ValueId>)>,
    tells: Vec<(Fact, ValueId)>,
}

impl Recording {
    fn absorb(&mut self, other: &Recording) {
        if other.reads.is_empty()
            && other.forces.is_empty()
            && other.open.is_empty()
            && other.tells.is_empty()
        {
            return;
        }
        self.reads.extend_from_slice(&other.reads);
        self.forces.extend_from_slice(&other.forces);
        self.open.extend_from_slice(&other.open);
        self.tells.extend_from_slice(&other.tells);
    }
}

/// An answer, with what its run depended on and did.
pub struct Record {
    answer: Answer,
    recording: Recording,
}

/// What a run did, as the record notes it.
pub enum Event {
    Read(Fact),
    Force(u32, Option<ValueId>),
    Open(Key, Option<ValueId>),
    Tell(Fact, ValueId),
    /// Something a record does not hold yet: the run is not kept.
    Unkept,
}

/// The records of a key: most keys have one, kept in place.
enum Records {
    One(Record),
    Many(Vec<Record>),
}

impl Records {
    fn all(&self) -> &[Record] {
        match self {
            Records::One(record) => std::slice::from_ref(record),
            Records::Many(records) => records,
        }
    }

    fn push(&mut self, record: Record) {
        match self {
            Records::Many(records) => records.push(record),
            Records::One(_) => {
                let Records::One(first) = std::mem::replace(self, Records::Many(Vec::new())) else {
                    unreachable!()
                };
                *self = Records::Many(vec![first, record]);
            }
        }
    }
}

pub struct Memory {
    pub remembers: bool,
    records: Map<Key, Records>,
    pub taken: u64,
}

impl Memory {
    pub fn new() -> Memory {
        Memory {
            remembers: true,
            records: Map::new(),
            taken: 0,
        }
    }
}

impl<R: Rules> Machine<R> {
    /// The run of the task's top frame did `event`.
    pub(crate) fn note(&mut self, id: TaskId, event: Event) {
        let space = self.task(id).space;
        let born = self.space(space).born;
        let Some(frame) = self.task_mut(id).frames.last_mut() else {
            return;
        };
        let Some(recording) = &mut frame.recording else {
            return;
        };
        match event {
            Event::Read(fact) => recording.reads.push((fact, space, born)),
            Event::Force(slot, value) => recording.forces.push((slot, value)),
            Event::Open(key, assumed) => recording.open.push((key, assumed)),
            Event::Tell(fact, value) => recording.tells.push((fact, value)),
            Event::Unkept => frame.recording = None,
        }
    }

    /// A frame returned `answer`: its run is kept, and what it depended on
    /// is what its asker's run depends on.
    pub(crate) fn remember(
        &mut self,
        id: TaskId,
        key: Key,
        recording: Option<Recording>,
        answer: Answer,
    ) {
        let Some(recording) = recording else {
            if let Some(asker) = self.task_mut(id).frames.last_mut() {
                asker.recording = None;
            }
            return;
        };
        if let Some(asker) = self.task_mut(id).frames.last_mut()
            && let Some(outer) = &mut asker.recording
        {
            outer.absorb(&recording);
        }
        if self.memory.remembers {
            let record = Record { answer, recording };
            match self.memory.records.get_mut(&key) {
                Some(records) => records.push(record),
                None => {
                    self.memory.records.insert(key, Records::One(record));
                }
            }
        }
    }

    /// A record of `key` that holds where the task asks it, done again:
    /// its tells told, and its answer given. False where none holds.
    pub(crate) fn take(&mut self, id: TaskId, question: Asked, key: Key) -> bool {
        if !self.memory.remembers {
            return false;
        }
        let Some(records) = self.memory.records.get(&key) else {
            return false;
        };
        let Some(at) = records
            .all()
            .iter()
            .position(|record| self.holds(id, record))
        else {
            return false;
        };
        let record = &self
            .memory
            .records
            .get(&key)
            .expect("records of the key")
            .all()[at];
        let (answer, recording) = (record.answer, record.recording.clone());
        self.memory.taken += 1;
        for (fact, value) in &recording.tells {
            if !self.tell_fact(id, *fact, *value) {
                // The tell conflicted, as it would have run: the task is gone.
                return true;
            }
        }
        if let Some(asker) = self.task_mut(id).frames.last_mut()
            && let Some(outer) = &mut asker.recording
        {
            outer.absorb(&recording);
        }
        let passed = self.passed(question, answer);
        self.goes_on_with(id, rules::Reply::Answer(passed));
        true
    }

    /// Whether what the record depended on holds where the task asks.
    fn holds(&self, id: TaskId, record: &Record) -> bool {
        let task = self.task(id);
        let (space, context) = (task.space, task.context);
        record.recording.reads.iter().all(|(_, read, born)| {
            self.spaces
                .get(*read)
                .is_some_and(|alive| alive.born == *born)
                && self.within(space, *read)
        }) && record
            .recording
            .forces
            .iter()
            .all(|(slot, value)| self.names.in_force(context.forces, *slot).flatten() == *value)
            && record
                .recording
                .open
                .iter()
                .all(|(key, assumed)| self.names.assumed(context.open, *key) == Some(*assumed))
            && record
                .recording
                .tells
                .iter()
                .all(|(fact, value)| self.tell_waits(id, *fact, *value).is_none())
    }

    /// How many answers were taken from the memory.
    pub fn answers_taken(&self) -> u64 {
        self.memory.taken
    }

    /// Whether answers are kept and taken again.
    pub fn remembers(&mut self, remembers: bool) {
        self.memory.remembers = remembers;
    }
}
