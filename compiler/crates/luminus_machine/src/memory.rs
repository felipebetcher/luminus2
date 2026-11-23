//! The memory over the machine (README, "The memory over the machine"):
//! an answer is kept with what its run depended on, and taken again where
//! the same question is asked and each of those still holds.
//!
//! Every question's run is kept but one that ran a round
//! (`../proof/rules/Memory.v`, `kept_kind`): no question makes a hole,
//! opens an attempt or makes a choice, since only an action's function is
//! handed what acts (`luminus_rules::Acting`), and a block's question,
//! whose rule is its try, keeps no record. So what a run depended on are
//! threshold reads, and what it did are tells and posts. A record holds what a step of the run reads
//! (`scratchpad/proof/rules/Memory.v`, `step_moves`), each where the record
//! is taken checked to answer as it did:
//! - each fact read, by its value: at least the value asked (`AtLeast`),
//!   or the final value found (`Final`);
//! - each context in force read, with what it found;
//! - each question asked, with what the questions open said of its key:
//!   not open, or open with what it assumed, since a question open where
//!   the record is taken answers from what it assumes, not from its rule;
//! - each tell, done again by the machine's tell where the record is taken;
//! - each action posted, posted again where the record is taken, where it
//!   is not posted around, by a task of its own (`posted_again`). An
//!   action keeps no record of its own and adds none to its poster's.
//!
//! A requirement the run made is part of it: the run is kept once every
//! requirement it made has passed (README: once the run has finished
//! whole), and what each requirement's run read and told is in the record
//! of every question open where it was made. A name the run made is the
//! same wherever the question is asked, as it is named by the question.
//! An action keeps no record, and what it does, its requirements among
//! it, is no part of its poster's run (`runs_recording`).
//!
//! The readings of the view (its depth, its types and values) are fixed by
//! the key, which holds the view.
//!
//! A record keeps the space its run was asked in. Inside an attempt in
//! the order of the source, only a record made inside that attempt is
//! taken: the attempt's steps are then a function of what it holds, not
//! of the order the runs outside it took theirs in, which the records
//! they made would carry in (which steps a record takes in one, the
//! actions it posts again, the conflict met first).
//!
//! Each run being recorded is a `Recording` in one table of slots: a frame
//! names the one of its rule's run, and a requirement its own and the ones
//! it belongs to, so a requirement that ends after its asker has returned
//! still finds them. A handle holds the number the run was made with, so a
//! copy of a task that names a run already ended finds nothing, even where
//! its slot holds a later run.
//!
//! A run's events are frozen into a segment when it ends, and the run that
//! asked it, and its record, name the segment: nothing is copied from one
//! run to the run around it.
//!
//! Taken where each holds, the record is the run done again
//! (`scratchpad/proof/rules/Grows.v`, `takes`): its tells told in turn, as
//! the asker would, only grow what the reads after them see.
//!
//! Time: a record is checked in O(what it holds), each read a read of the
//! machine, and taken in O(its tells); a run's events join the run around it in O(1). Space: each
//! event once.

use luminus_rules::Runs;
use luminus_rules::{Answer, Asked, Rules, ValueId};
use luminus_structures::{Column, Id, Slots, Table};

use crate::SpaceId;
use crate::names::Key;
use crate::spaces::Fact;
use crate::task::Bottom;
use crate::{Machine, TaskId};

/// One thing a run depended on or did, as a record holds it.
#[derive(Clone, Copy)]
enum Noted {
    /// A fact read at least at a value.
    AtLeast(Fact, ValueId),
    /// A fact read final, with its value.
    Final(Fact, ValueId),
    /// A context in force read, with what it found.
    Force(u32, Option<ValueId>),
    /// A question asked, with what the questions open said of its key.
    Open(Key, Option<Option<ValueId>>),
    /// A tell.
    Tell(Fact, ValueId),
    /// An action posted, on the view of the variables it names: posted
    /// again where the record is taken.
    Posted(Asked, luminus_rules::Uses),
    /// What the maker of a hole said it is, as read.
    Described(luminus_rules::Cell, Option<ValueId>),
    /// What a run noted, frozen when it ended: every event of it, named
    /// and not copied.
    Segment(Segment),
}

/// The events of a run, frozen once it ends: what the runs around it and
/// its record name.
type Segment = Id<Vec<Noted>>;

/// What a run has depended on and done so far.
pub struct Recording {
    /// The number it was made with: its handle's.
    made: u64,
    /// The space it was asked in, with when that space was made.
    asked_in: (SpaceId, u64),
    noted: Vec<Noted>,
    /// The requirements it made that have not ended.
    outstanding: u32,
    /// Its question and answer, once its rule has returned.
    finished: Option<(Key, Answer)>,
    /// Something a record does not hold was done: it is not kept.
    unkept: bool,
}

impl Recording {
    /// What another run noted, frozen, becomes part of this one: named, in
    /// O(1). A run that will not be kept notes nothing more: no record is
    /// made of it.
    fn absorb(&mut self, noted: Option<Noted>, unkept: bool) {
        self.unkept |= unkept;
        if self.unkept {
            self.noted = Vec::new();
        } else {
            self.noted.extend(noted);
        }
    }
}

/// An answer, with what its run depended on and did, frozen: none where it
/// depended on nothing.
pub struct Record {
    answer: Answer,
    noted: Option<Noted>,
    /// The space its run was asked in, with when that space was made.
    asked_in: (SpaceId, u64),
}

/// What a run did, as the record notes it.
pub enum Event {
    AtLeast(Fact, ValueId),
    Final(Fact, ValueId),
    Force(u32, Option<ValueId>),
    Open(Key, Option<Option<ValueId>>),
    Tell(Fact, ValueId),
    Posted(Asked, luminus_rules::Uses),
    Described(luminus_rules::Cell, Option<ValueId>),
    /// Something a record does not hold: the run is not kept.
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

/// A run being recorded: its slot, and the number it was made with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordingId {
    slot: Id<Recording>,
    made: u64,
}

pub struct Memory {
    pub remembers: bool,
    /// The records of each key, by the key's handle.
    records: Column<crate::names::KeyName, Records>,
    /// The events of the runs that ended, frozen.
    segments: Table<Vec<Noted>>,
    recordings: Slots<Recording>,
    made: u64,
}

impl Memory {
    pub fn new() -> Memory {
        Memory {
            remembers: true,
            records: Column::new(),
            segments: Table::new(),
            recordings: Slots::new(),
            made: 0,
        }
    }

    /// A run asked in `asked_in` starts being recorded.
    pub fn start(&mut self, asked_in: (SpaceId, u64)) -> RecordingId {
        self.made += 1;
        let slot = self.recordings.insert(Recording {
            made: self.made,
            asked_in,
            noted: Vec::new(),
            outstanding: 0,
            finished: None,
            unkept: false,
        });
        RecordingId {
            slot,
            made: self.made,
        }
    }

    fn get(&mut self, id: RecordingId) -> Option<&mut Recording> {
        self.recordings
            .get_mut(id.slot)
            .filter(|recording| recording.made == id.made)
    }

    fn remove(&mut self, id: RecordingId) -> Option<Recording> {
        self.get(id)?;
        self.recordings.remove(id.slot)
    }

    /// What the run `from` did becomes part of the run `into`; where `from`
    /// was dropped, `into` is not kept.
    fn absorb(&mut self, from: RecordingId, into: RecordingId) {
        let Some(child) = self.get(from) else {
            if let Some(into) = self.get(into) {
                into.absorb(None, true);
            }
            return;
        };
        let (noted, unkept) = (std::mem::take(&mut child.noted), child.unkept);
        let frozen = self.freeze(noted);
        if let Some(into) = self.get(into) {
            into.absorb(frozen, unkept);
        }
        self.recordings
            .get_mut(from.slot)
            .expect("the run just read")
            .noted = frozen.into_iter().collect();
    }

    /// Events frozen, to be named: none where there are none, the one
    /// segment where they are one.
    fn freeze(&mut self, noted: Vec<Noted>) -> Option<Noted> {
        match noted.as_slice() {
            [] => None,
            [Noted::Segment(segment)] => Some(Noted::Segment(*segment)),
            _ => Some(Noted::Segment(self.segments.push(noted))),
        }
    }

    /// The events a frozen event names, in order, segments opened: a loop
    /// with a stack of its own.
    fn events(&self, noted: Option<Noted>) -> impl Iterator<Item = Noted> + '_ {
        let mut pending: Vec<Noted> = noted.into_iter().collect();
        std::iter::from_fn(move || {
            loop {
                match pending.pop()? {
                    Noted::Segment(segment) => {
                        pending.extend(self.segments[segment].iter().rev().copied());
                    }
                    event => return Some(event),
                }
            }
        })
    }
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// The recording the task's next event goes to: its top frame's, or,
    /// with no frame, the run of the requirement it is. A requirement
    /// running in place is in its requirer's run, as a question is.
    fn current_recording(&self, id: TaskId) -> Option<RecordingId> {
        let task = self.task(id);
        match (task.frames.last(), task.bottom) {
            (Some(frame), _) => frame.recording,
            (None, Bottom::Requirement { own, .. }) => own,
            (None, _) => None,
        }
    }

    /// The run the task is in did `event`.
    pub(crate) fn note(&mut self, id: TaskId, event: Event) {
        let Some(current) = self.current_recording(id) else {
            return;
        };
        let Some(recording) = self.memory.get(current) else {
            return;
        };
        if recording.unkept {
            return;
        }
        match event {
            Event::AtLeast(fact, value) => recording.noted.push(Noted::AtLeast(fact, value)),
            Event::Final(fact, value) => recording.noted.push(Noted::Final(fact, value)),
            Event::Force(slot, value) => recording.noted.push(Noted::Force(slot, value)),
            Event::Open(key, assumed) => recording.noted.push(Noted::Open(key, assumed)),
            Event::Tell(fact, value) => recording.noted.push(Noted::Tell(fact, value)),
            Event::Posted(action, uses) => recording.noted.push(Noted::Posted(action, uses)),
            Event::Described(hole, read) => recording.noted.push(Noted::Described(hole, read)),
            Event::Unkept => {
                recording.unkept = true;
                recording.noted = Vec::new();
            }
        }
    }

    /// Every run the task is in: those of its frames, and, where it is a
    /// requirement, its own and the runs it belongs to.
    pub(crate) fn runs_of(&self, id: TaskId) -> Vec<RecordingId> {
        let task = self.task(id);
        let own = match task.bottom {
            Bottom::Requirement { own, .. } => own,
            _ => None,
        };
        task.frames
            .iter()
            .filter_map(|frame| frame.recording)
            .chain(own)
            .chain(task.belongs_to.iter().copied())
            .collect()
    }

    /// The task's runs are dropped: its state is copied, so they would be
    /// told twice what it does, and a requirement of theirs may pass twice.
    /// A run that would take one in is not kept (`Memory::absorb`).
    pub(crate) fn unkeep_runs(&mut self, id: TaskId) {
        for run in self.runs_of(id) {
            self.memory.remove(run);
        }
    }

    /// The runs a step of the task is part of: those of its frames above
    /// the innermost action's, an action's run being no record and adding
    /// nothing to its poster's; with no action's frame, every run it is in.
    fn runs_recording(&self, id: TaskId) -> Vec<RecordingId> {
        let frames = &self.task(id).frames;
        match frames
            .iter()
            .rposition(|frame| self.is_action(frame.question))
        {
            Some(action) => frames[action + 1..]
                .iter()
                .filter_map(|frame| frame.recording)
                .collect(),
            None => self.runs_of(id),
        }
    }

    /// A requirement is made by the task: it belongs to every run the step
    /// is part of, which waits for it.
    pub(crate) fn requirement_runs(&mut self, id: TaskId) -> Vec<RecordingId> {
        let runs = self.runs_recording(id);
        for run in &runs {
            if let Some(recording) = self.memory.get(*run) {
                recording.outstanding += 1;
            }
        }
        runs
    }

    /// A requirement passed: what its run did is part of each run it
    /// belongs to, which may then be kept.
    pub(crate) fn requirement_passed(
        &mut self,
        own: Option<RecordingId>,
        belongs_to: &[RecordingId],
    ) {
        let done = own
            .and_then(|own| self.memory.remove(own))
            .map(|done| (self.memory.freeze(done.noted), done.unkept));
        for run in belongs_to {
            let Some(recording) = self.memory.get(*run) else {
                continue;
            };
            match done {
                Some((noted, unkept)) => recording.absorb(noted, unkept),
                None => recording.unkept = true,
            }
            recording.outstanding -= 1;
            if recording.outstanding == 0 && recording.finished.is_some() {
                self.finalize(*run);
            }
        }
    }

    /// A frame returned `answer`: its run is kept once its requirements
    /// have passed, and what it did is part of its asker's run.
    pub(crate) fn remember(
        &mut self,
        id: TaskId,
        key: Key,
        run: Option<RecordingId>,
        answer: Answer,
    ) {
        let asker = self.current_recording(id);
        let Some(run) = run else {
            if let Some(asker) = asker.and_then(|asker| self.memory.get(asker)) {
                asker.unkept = true;
            }
            return;
        };
        if let Some(asker) = asker {
            self.memory.absorb(run, asker);
        }
        if let Some(recording) = self.memory.get(run) {
            recording.finished = Some((key, answer));
            if recording.outstanding == 0 {
                self.finalize(run);
            }
        }
    }

    /// A run that finished whole: kept, unless it did what a record does
    /// not hold.
    fn finalize(&mut self, run: RecordingId) {
        let Some(recording) = self.memory.remove(run) else {
            return;
        };
        let Some((key, answer)) = recording.finished else {
            return;
        };
        if recording.unkept || !self.memory.remembers {
            return;
        }
        let record = Record {
            answer,
            noted: self.memory.freeze(recording.noted),
            asked_in: recording.asked_in,
        };
        match self.memory.records.get_mut(key) {
            Some(records) => records.push(record),
            None => {
                self.memory.records.insert(key, Records::One(record));
            }
        }
    }

    /// A record of `key` that holds where the task asks it, done again:
    /// its tells told, and its answer given. False where none holds.
    pub(crate) fn take(&mut self, id: TaskId, question: Asked, key: Key) -> bool {
        if !self.memory.remembers {
            return false;
        }
        let Some(records) = self.memory.records.get(key) else {
            return false;
        };
        let ordered = self.ordered_around(self.task(id).space);
        let Some(at) = records
            .all()
            .iter()
            .position(|record| self.made_inside_order(ordered, record) && self.holds(id, record))
        else {
            return false;
        };
        let record = &self
            .memory
            .records
            .get(key)
            .expect("records of the key")
            .all()[at];
        let (answer, noted) = (record.answer, record.noted);
        self.counts.taken_from_memory += 1;
        let done: Vec<Noted> = self
            .memory
            .events(noted)
            .filter(|event| matches!(event, Noted::Tell(..) | Noted::Posted(..)))
            .collect();
        let mut posted = 0;
        for event in done {
            match event {
                Noted::Tell(fact, value) => {
                    if !self.tell_fact(id, fact, value) {
                        // The tell conflicted, as it would have run: the
                        // task is gone.
                        return true;
                    }
                }
                Noted::Posted(action, uses) => {
                    self.posted_again(id, (action, uses), posted);
                    posted += 1;
                }
                _ => unreachable!("only what a run did is done again"),
            }
        }
        if let Some(asker) = self
            .current_recording(id)
            .and_then(|asker| self.memory.get(asker))
        {
            asker.absorb(noted, false);
        }
        let passed = self.passed(question, answer);
        self.goes_on_with(id, luminus_rules::Reply::Answer(passed));
        true
    }

    /// Whether the record was made inside `ordered`, the attempt in the
    /// order of the source the taker stands in, where it stands in one.
    fn made_inside_order(&self, ordered: Option<SpaceId>, record: &Record) -> bool {
        let Some(ordered) = ordered else {
            return true;
        };
        let (space, born) = record.asked_in;
        self.spaces.get(space).is_some_and(|it| it.born == born) && self.within(space, ordered)
    }

    /// Whether what the record depended on holds where the task asks.
    fn holds(&self, id: TaskId, record: &Record) -> bool {
        let task = self.task(id);
        let context = task.context;
        self.memory.events(record.noted).all(|noted| match noted {
            Noted::AtLeast(fact, value) => self.at_least_seen(id, fact, value),
            Noted::Final(fact, value) => self.final_seen(id, fact) == Some(value),
            Noted::Force(slot, value) => {
                self.names.in_force(context.forces, slot).flatten() == value
            }
            Noted::Open(key, assumed) => self.names.assumed(context.open, key) == assumed,
            Noted::Tell(fact, value) => match fact {
                Fact::Made(hole) if hole.is_hole() => {
                    self.tell_hole_waits(task.space, hole, value).is_empty()
                }
                _ => self.tell_waits(id, fact, value).is_none(),
            },
            // Posting depends on nothing: it is done again where taken.
            Noted::Posted(..) => true,
            Noted::Described(hole, read) => self.description_seen(task.space, hole) == read,
            Noted::Segment(_) => unreachable!("segments are opened by `events`"),
        })
    }

    /// A run starts being recorded, for a frame or a requirement asked in
    /// `space`.
    pub(crate) fn start_recording(&mut self, space: crate::SpaceId) -> RecordingId {
        let born = self.space(space).born;
        self.memory.start((space, born))
    }

    /// How many answers were taken from the memory.
    pub fn answers_taken(&self) -> u64 {
        self.counts.taken_from_memory
    }

    /// Whether answers are kept and taken again.
    pub fn remembers(&mut self, remembers: bool) {
        self.memory.remembers = remembers;
    }
}
