//! A read of every value of a hole's class (Machine.v `Each`, `taken_up`).
//!
//! The class of a hole in a space's view is the values the equations on
//! the space's line hold equal to the value the hole leads to
//! (`class_of`). A read of it waits until the class holds a value, as a
//! final read of the hole waits for its head. Then it is posted in the
//! reader's space, as an action is (`Fact::Posted`, under the name of the
//! read's place), its run is kept as it is (a copy of its top frame), and
//! the reader goes on with no value. As every step ends, each read a
//! space's view holds is taken up at each value of the class in that
//! view: a copy of the kept frame, given the value, runs as a run of its
//! own, posted where the read and the value first meet, so it runs once
//! there and in each space inside, as an action does. It stands at the
//! place of its run under the name of the space it is posted in, after
//! every run of an action or an equation there, and two runs taken up are
//! ordered by the places of their reads, then by the language's order of
//! their values. It ends where its body answers (`Verb::TakenUp`); a
//! refusal is a conflict.
//!
//! This is LVish's handler (Kuper, Turon, Krishnaswami and Newton,
//! "Freeze after writing", POPL 2014, §3.1): a callback run for every
//! event at or below the state, past and future. Run for the first value
//! or the latest, it would follow the order (their Example 5); run for
//! each, what the runs tell together is the same in every order, where
//! what each tells is entailed by its value. A copy is the run as the
//! trials copy it (`trail.rs`): a frame is `Copy`, and its bytes are
//! taken up again.
//!
//! Machine.v sweeps every space after every step. Here a step notes what
//! may grow a class: a hole bound, an equation posted, a space kept, a
//! read posted. Each read is watched by the holes and values its class
//! reached when it was last taken up, so a step reads only the reads it
//! moved. For each, the spaces whose view may hold more of the class than
//! the space around are the holders of the bindings and the equations the
//! class reaches inside the read's space; each is read, outermost first.
//!
//! Time: a read posted is O(its frame); a read moved is O(the bindings and
//! equations its class reaches, each with its holders, and for each space
//! among those holders the class in that space's view), and a run taken
//! up O(its frame). A step that moves no read costs nothing here.

use std::any::TypeId;

use luminus_rules::{Asked, Cell, Reply, Rules, Runs, Shape, Value as _, ValueId};

use crate::holes::Lead;
use crate::names::{Binding, Context, Place};
use crate::spaces::{Fact, Failure};
use crate::task::{Bottom, Frame, State, Task};
use crate::{Key, Machine, SpaceId, TaskId};

/// The type a read of a class is posted under, its value the read's name.
struct Reading;

/// The type a run taken up is posted under, its value the value it is
/// given, its view the read.
struct TakenUp;

/// A read of a class posted: the hole, and the run as it was when it read.
pub(crate) struct Reader {
    hole: Cell,
    frame: Frame,
    context: Context,
}

/// A run taken up: the read, the value, and the place of the read.
#[derive(Clone, Copy)]
pub(crate) struct Taken {
    reader: Key,
    value: ValueId,
    read_at: Place,
}

/// What a read's class reached, by which a step that moves it finds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Watched {
    Hole(Cell),
    Value(ValueId),
}

/// The reads posted, the runs taken up, what each read is watched by, and
/// what the step moved.
#[derive(Default)]
pub(crate) struct Readers {
    posted: luminus_structures::Map<Key, Reader>,
    taken: luminus_structures::Map<Key, Taken>,
    watchers: luminus_structures::Map<Watched, Vec<Key>>,
    moved: Vec<Watched>,
    fresh: Vec<Key>,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// The task reads every value of `hole`'s class, which holds one: the
    /// read is posted in its space, where it is not posted there or
    /// around, its run kept as it is; the task goes on with no value.
    pub(crate) fn read_every_value(&mut self, id: TaskId, hole: Cell) {
        let (space, context) = (self.task(id).space, self.task(id).context);
        // Named as Machine.v names it, by where it is made (`hole_of`).
        let name = self
            .names
            .hole_here(context.open, context.place, context.run, ().id());
        let key = self.names.key(
            Asked {
                question: TypeId::of::<Reading>(),
                value: name.id(),
            },
            None,
        );
        let posted = Fact::Posted(key);
        if self.innermost_holder(space, posted).is_none() {
            self.space_mut(space).layer.set(posted, ().id());
            self.holders.entry(posted).or_default().push(space);
            if !self.readers.posted.contains_key(&key) {
                let top = self.task(id).frames.last().expect("a read runs in a rule");
                let (rule, question, frame_key, asker, dispatch) =
                    (top.rule, top.question, top.key, top.asker, top.dispatch);
                let frame = Frame {
                    rule: self.rules.copy(&mut self.frames, rule),
                    question,
                    key: frame_key,
                    asker,
                    dispatch,
                    recording: None,
                };
                self.readers.posted.insert(
                    key,
                    Reader {
                        hole,
                        frame,
                        context,
                    },
                );
            }
            self.readers.fresh.push(key);
        }
        self.goes_on_with(id, Reply::Read(Ok(None)));
    }

    /// A step bound `hole`: a class that reached it may grow.
    pub(crate) fn note_bound(&mut self, hole: Cell) {
        self.readers.moved.push(Watched::Hole(hole));
    }

    /// A step posted the equation of `first` and `second`: their classes
    /// are one.
    pub(crate) fn note_equated(&mut self, first: ValueId, second: ValueId) {
        self.readers.moved.push(Watched::Value(first));
        self.readers.moved.push(Watched::Value(second));
    }

    /// A space kept joined `facts` into the space around: each binding and
    /// equation is seen there now, and each read posted is read there.
    pub(crate) fn note_joined(&mut self, facts: &[(Fact, ValueId)]) {
        for (fact, _) in facts {
            match fact {
                Fact::Made(hole) => self.note_bound(*hole),
                Fact::Posted(key) => {
                    if let Some(&(first, second)) = self.equations.get(key) {
                        self.note_equated(first, second);
                    } else if self.readers.posted.contains_key(key) {
                        self.readers.fresh.push(*key);
                    }
                }
                _ => {}
            }
        }
    }

    /// As a step ends, each read it moved is taken up at each value of its
    /// class in each view that holds the read (Machine.v `taken_up`).
    pub(crate) fn take_up_readers(&mut self) {
        if self.readers.fresh.is_empty() && self.readers.moved.is_empty() {
            return;
        }
        let mut moved = std::mem::take(&mut self.readers.fresh);
        for watched in std::mem::take(&mut self.readers.moved) {
            if let Some(readers) = self.readers.watchers.get(&watched) {
                moved.extend(readers.iter().copied());
            }
        }
        moved.sort_by_key(|key| key.index());
        moved.dedup();
        for reader in moved {
            self.take_up_reader(reader);
        }
    }

    /// `reader` taken up at each value of its class it is not taken up at,
    /// in each space whose view holds it; dropped where no space holds it.
    fn take_up_reader(&mut self, reader: Key) {
        let Some(hole) = self.readers.posted.get(&reader).map(|posted| posted.hole) else {
            return;
        };
        let holders = self
            .holders
            .get(&Fact::Posted(reader))
            .cloned()
            .unwrap_or_default();
        if holders.is_empty() {
            let gone = self.readers.posted.remove(&reader).expect("a read posted");
            self.rules.remove(&mut self.frames, gone.frame.rule);
            return;
        }
        for holder in holders {
            let (mut spaces, watched) = self.class_reach(holder, hole);
            for watch in watched {
                let readers = self.readers.watchers.entry(watch).or_default();
                if !readers.contains(&reader) {
                    readers.push(reader);
                }
            }
            spaces.sort_by_key(|space| self.depth_of_space(*space));
            for space in spaces {
                for value in self.class_values(space, hole) {
                    self.take_up_at(space, reader, value);
                }
            }
        }
    }

    /// The class of `hole` in `space`'s view: the values its equations hold
    /// equal to the value the hole leads to, each read where it leads;
    /// none where it leads to no value (Machine.v `class_values`).
    pub(crate) fn class_values(&self, space: SpaceId, hole: Cell) -> Vec<ValueId> {
        let Lead::Term(lead) = self.lead_hole(space, hole) else {
            return Vec::new();
        };
        let mut values = Vec::new();
        for value in self.class_of(space, lead) {
            if let Lead::Term(value) = self.lead_value(space, value)
                && !values.contains(&value)
            {
                values.push(value);
            }
        }
        values
    }

    /// What the class of `hole` reaches from `holder`'s line and inside it:
    /// the spaces inside `holder` that bind a hole or hold an equation it
    /// reaches, `holder` first, whose views may hold more of it than the
    /// views around; and each hole and value it reaches, which a step that
    /// moves the class moves.
    fn class_reach(&self, holder: SpaceId, hole: Cell) -> (Vec<SpaceId>, Vec<Watched>) {
        let mut spaces = vec![holder];
        let mut watched = Vec::new();
        let mut pending = vec![Watched::Hole(hole)];
        let mut seen = luminus_structures::Set::new();
        let mut parts = Vec::new();
        let seen_from = |space: SpaceId| self.within(space, holder) || self.within(holder, space);
        while let Some(next) = pending.pop() {
            if !seen.insert(next) {
                continue;
            }
            watched.push(next);
            match next {
                Watched::Hole(hole) => {
                    for binder in self.holders.get(&Fact::Made(hole)).into_iter().flatten() {
                        if !seen_from(*binder) {
                            continue;
                        }
                        if self.within(*binder, holder) && !spaces.contains(binder) {
                            spaces.push(*binder);
                        }
                        if let Some(value) = self.space(*binder).layer.get(Fact::Made(hole)) {
                            pending.push(Watched::Value(value));
                        }
                    }
                }
                Watched::Value(value) => {
                    parts.clear();
                    if let Shape::Refers(hole) = self.shape(value, &mut parts) {
                        pending.push(Watched::Hole(hole));
                    }
                    for key in self.equated_by.get(&value).into_iter().flatten() {
                        let mut held = false;
                        for poster in self.holders.get(&Fact::Posted(*key)).into_iter().flatten() {
                            if !seen_from(*poster) {
                                continue;
                            }
                            held = true;
                            if self.within(*poster, holder) && !spaces.contains(poster) {
                                spaces.push(*poster);
                            }
                        }
                        if held {
                            let (first, second) = self.equations[key];
                            pending.push(Watched::Value(if first == value {
                                second
                            } else {
                                first
                            }));
                        }
                    }
                }
            }
        }
        (spaces, watched)
    }

    /// How many spaces stand around `space`.
    fn depth_of_space(&self, space: SpaceId) -> usize {
        let mut depth = 0;
        let mut at = self.space(space).around;
        while let Some(around) = at {
            depth += 1;
            at = self.space(around).around;
        }
        depth
    }

    /// `reader` taken up at `value` in `space`, where it is not taken up
    /// there or around: posted there, and a copy of its run, given the
    /// value, a task of its own at the place of its run.
    fn take_up_at(&mut self, space: SpaceId, reader: Key, value: ValueId) {
        let view = self.names.scope_of(&[Binding {
            kind: (reader.index() as u64).id(),
            value: None,
            known: None,
        }]);
        let key = self.names.key(
            Asked {
                question: TypeId::of::<TakenUp>(),
                value,
            },
            view,
        );
        let posted = Fact::Posted(key);
        if self.innermost_holder(space, posted).is_some() {
            return;
        }
        let read = &self.readers.posted[&reader];
        let (context, frame) = (read.context, &read.frame);
        let (rule, question, frame_key, asker, dispatch) = (
            frame.rule,
            frame.question,
            frame.key,
            frame.asker,
            frame.dispatch,
        );
        self.readers.taken.insert(
            key,
            Taken {
                reader,
                value,
                read_at: context.place,
            },
        );
        self.space_mut(space).layer.set(posted, ().id());
        self.holders.entry(posted).or_default().push(space);
        let base = self.names.run_place(self.space(space).name, key);
        let context = Context {
            place: self.names.enter(base),
            run: Some(crate::Run {
                action: key,
                outside: self.names.depth_of_place(base),
            }),
            ..context
        };
        let mut task = Task::asking(luminus_rules::Verb::Leave, Bottom::TakenUp, context, space);
        task.frames.push(Frame {
            rule: self.rules.copy(&mut self.frames, rule),
            question,
            key: frame_key,
            asker,
            dispatch,
            recording: None,
        });
        task.state = State::Resume(Reply::Read(Ok(Some(value))));
        let id = self.add_task(task);
        self.ready(id);
    }

    /// A run taken up answered: it ends, and a refusal is a conflict.
    pub(crate) fn taken_up_ended(&mut self, id: TaskId, answer: luminus_rules::Answer) {
        let task = self.task(id);
        let (space, under) = (task.space, task.context.open);
        let value = task
            .context
            .run
            .and_then(|run| self.readers.taken.get(&run.action))
            .expect("a run taken up runs as one")
            .value;
        self.remove_task(id);
        if let Err(refused) = answer {
            self.conflict(space, Failure::Untaken { value, refused }, under);
        }
    }

    /// The order of two runs one of which is taken up: after every run of
    /// an action or an equation, and two by the places of their reads,
    /// then by the language's order of their values; `None` where neither
    /// is.
    pub(crate) fn order_of_taken(&self, one: Key, other: Key) -> Option<std::cmp::Ordering> {
        use std::cmp::Ordering;
        match (self.readers.taken.get(&one), self.readers.taken.get(&other)) {
            (None, None) => None,
            (Some(_), None) => Some(Ordering::Greater),
            (None, Some(_)) => Some(Ordering::Less),
            (Some(first), Some(second)) => {
                let places = if self.names.same_place(first.read_at, second.read_at) {
                    Ordering::Equal
                } else if self.earlier(first.read_at, second.read_at) {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
                let described = |hole| self.description(hole);
                Some(places.then_with(|| {
                    self.order_counted(
                        "two runs taken up at values of a class",
                        (first.value, second.value),
                        &described,
                    )
                }))
            }
        }
    }

    /// Every read a space's view holds is taken up at every value of its
    /// class in that view, there or around: the scan `take_up_readers`
    /// replaces, which the audit holds it to.
    pub(crate) fn readers_by_scan(&self) -> Result<(), String> {
        for (reader, posted) in self.readers.posted.iter() {
            for space in self.spaces.ids() {
                if self
                    .innermost_holder(space, Fact::Posted(*reader))
                    .is_none()
                {
                    continue;
                }
                for value in self.class_values(space, posted.hole) {
                    let taken = self.readers.taken.iter().any(|(key, taken)| {
                        taken.reader == *reader
                            && taken.value == value
                            && self.innermost_holder(space, Fact::Posted(*key)).is_some()
                    });
                    if !taken {
                        return Err(format!(
                            "the read {reader:?} is not taken up in {space:?} at {value:?}"
                        ));
                    }
                }
            }
        }
        Ok(())
    }
}
