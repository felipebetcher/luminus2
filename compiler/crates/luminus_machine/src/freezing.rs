//! Facts read whole (Machine.v `whole`, `held_whole`, `reads_whole`,
//! `to_freeze`, `answered`, `freeze`, `moved_frozen`, `faulted`).
//!
//! A fact can be listed read whole (`luminus_rules::Union`), with the
//! value it starts from: a set many rules add to. A `Final` read of it
//! that its value does not answer waits, as a read of a hole's settled
//! value does. A barrier answers them (`choosing.rs`), as its decision
//! where no choice inside it is left: every such read inside it is
//! answered at once, each by the space that freezes it for its reader,
//! the innermost on the reader's line, but rounds, told the fact on its
//! line to its frame (`made_here`). That space freezes the fact at what it
//! holds, what was told or else the value it starts from, and the reader
//! goes on with that value. The barrier being stable, nothing outside it
//! can tell the fact or wake a task inside it, so what it holds is what
//! every order holds there (Kuper, Turon, Krishnaswami and Newton, "Freeze
//! after writing", POPL 2014). A round never freezes: its run may start
//! again. All are frozen at one barrier, so no order among them shows: a
//! reader of one that tells another meets the fault below in every order.
//!
//! A write that then moves what the space sees of a frozen fact is a fault
//! of the language's rules, not a refusal of the program: a rule read the
//! total and fed it back. The run ends there (`Ending::Faulted`), naming
//! the fact, the space that froze it and the space whose layer moved it.
//! No attempt catches it. A write that moves nothing is nothing.
//!
//! In place of Machine.v's scans:
//! - A task that waits to read a whole fact is listed, as it is counted
//!   (`recount`), on the space that freezes it for it. So a barrier finds
//!   its readers in the lists of the spaces inside it, and never looks at
//!   the tasks. A list is pruned as it is read; a structure that moves a
//!   task (a trial opened, a space kept or given back) counts it anew,
//!   which lists it anew.
//! - Each fact keeps the spaces that froze it (`freezers`), and a tell that
//!   changes a layer notes the fact where one did; after each step the
//!   noted facts are checked against what their freezers hold. Only the
//!   spaces are read, so the memory of answers is unchanged
//!   (`moved_frozen_same`, `rules/Memory.v`).
//!
//! Time: O(d) to list a reader, d the spaces from it out to the space
//! that freezes for it; O(the spaces inside a barrier and the readers
//! listed on them) where it freezes; O(the freezes of the fact · d) for a tell that changes a layer of
//! a fact frozen somewhere, and nothing for any other tell.

use luminus_rules::Runs;
use luminus_rules::{Asking, Cell, Reply, Rules, ValueId, Verb};

use crate::memory::Event;
use crate::names::Place;
use crate::spaces::{Fact, SpaceKind};
use crate::task::{State, Wait};
use crate::{Machine, SpaceId, TaskId};

/// A fault of the rules, where the run ends.
#[derive(Clone, Copy, Debug)]
pub enum Fault {
    /// A write moved a fact a space froze: the fact, the space that froze
    /// it, and the space whose layer holds what moved it, each by its name
    /// (Machine.v `FedBack`).
    Moved {
        fact: Fact,
        frozen_in: Place,
        written_in: Place,
    },
    /// A hole its maker decides, told in the space named by another than
    /// its rule (Machine.v `Twice`).
    Twice { hole: Cell, seen_in: Place },
    /// A read of what a hole is bound to by its rule, where its maker does
    /// not decide it: its binding is whichever value was told first.
    NotDecided { hole: Cell, read_in: Place },
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// Where the fact is declared read whole, the value it starts from. A
    /// hole is final at any value it holds, so only a block's fact can be.
    pub(crate) fn whole(&self, fact: Fact) -> Option<ValueId> {
        match fact {
            Fact::Owned { kind, form, .. } => self.rules.whole(kind, form),
            Fact::Made(_) | Fact::Unmade(_) | Fact::Posted(_) => None,
        }
    }

    /// What `space` holds of a fact read whole: what was told of it, or,
    /// where nothing was, the value it starts from (Machine.v `held_whole`).
    fn held_whole(&self, space: SpaceId, fact: Fact) -> Option<ValueId> {
        match fact {
            Fact::Made(hole) if hole.is_hole() => self.settled_value(space, hole),
            _ => self.held(space, fact).or_else(|| self.whole(fact)),
        }
    }

    /// Some hole's settled value may have moved: every hole a space froze
    /// is checked once the step is done.
    pub(crate) fn note_settled_written(&mut self) {
        let settled: Vec<Fact> = self
            .freezers
            .keys()
            .filter(|fact| matches!(fact, Fact::Made(_)))
            .copied()
            .collect();
        self.written.extend(settled);
    }

    /// The whole fact the task waits to read, where it waits on one; or the
    /// hole whose settled value it waits to read, where the hole leads to a
    /// value: a hole's values only grow, as a fact read whole does, and
    /// are read once nothing can tell it more (Machine.v `reads_whole`).
    fn whole_read(&self, id: TaskId) -> Option<Fact> {
        match self.task(id).state {
            State::Perform(Verb::Ask(Asking::Final(fact))) => {
                let fact = self.fact_seen(fact);
                (self.whole(fact).is_some() && self.waits(id) == Some(Wait::Fact(fact)))
                    .then_some(fact)
            }
            State::Perform(Verb::Ask(Asking::Settled(_, hole))) => self
                .settled_value(self.task(id).space, hole.cell())
                .map(|_| Fact::Made(hole.cell())),
            _ => None,
        }
    }

    /// The task, where it waits to read a whole fact, listed on the space
    /// that freezes it for it.
    pub(crate) fn list_whole_reader(&mut self, id: TaskId) {
        if let Some((space, _)) = self.freezer_of(id) {
            self.space_mut(space).whole_readers.insert(id);
        }
    }

    /// The space that freezes for the task the whole fact it waits to
    /// read, and the fact: the innermost on its line, but rounds, told the
    /// fact on its line to its frame (Machine.v `reads_whole`).
    fn freezer_of(&self, id: TaskId) -> Option<(SpaceId, Fact)> {
        self.tasks.get(id)?;
        let fact = self.whole_read(id)?;
        self.chain(self.task(id).space)
            .into_iter()
            .find(|space| {
                !matches!(self.space(*space).kind, SpaceKind::Round { .. })
                    && self.made_here(*space, fact)
            })
            .map(|space| (space, fact))
    }

    /// The readers of whole facts listed on the spaces inside `barrier`,
    /// each with the space that freezes for it, inside the barrier, and the
    /// fact; the lists pruned of those that read no more there.
    fn whole_readers_within(&mut self, barrier: SpaceId) -> Vec<(TaskId, SpaceId, Fact)> {
        let mut readers = Vec::new();
        for space in self.subtree(barrier) {
            let listed: Vec<TaskId> = self.space(space).whole_readers.iter().copied().collect();
            for id in listed {
                match self.freezer_of(id) {
                    Some((freezer, fact)) if freezer == space => readers.push((id, space, fact)),
                    _ => {
                        self.space_mut(space).whole_readers.remove(&id);
                    }
                }
            }
        }
        readers
    }

    /// The step of a barrier with no choice left: every fact read whole
    /// and every hole's settled value a task inside it waits to read is
    /// frozen, all at once, each by the space that freezes it for its
    /// reader, and every reader answered (Machine.v `freeze`). No order
    /// among them shows: a reader of one that tells another is the fault
    /// in every order. False where none is read.
    pub(crate) fn freeze(&mut self, barrier: SpaceId) -> bool {
        let readers = self.whole_readers_within(barrier);
        let mut values = Vec::new();
        for (id, space, fact) in readers {
            if let Some(value) = self.held_whole(space, fact) {
                values.push((id, space, fact, value));
            }
        }
        if values.is_empty() {
            return false;
        }
        for (id, space, fact, value) in values {
            if !self.space(space).frozen.iter().any(|(of, _)| *of == fact) {
                self.space_mut(space).frozen.push((fact, value));
                let freezers = self.freezers.entry(fact).or_default();
                if !freezers.contains(&space) {
                    freezers.push(space);
                }
            }
            self.space_mut(space).whole_readers.remove(&id);
            self.answer_total(id, Some(value));
        }
        true
    }

    /// The reader of a total goes on with what it read: a fact read whole
    /// its value, a settled read the value or, where the hole leads to
    /// none, none.
    fn answer_total(&mut self, id: TaskId, value: Option<ValueId>) {
        self.note(id, Event::Unkept);
        let reply = match self.task(id).state {
            State::Perform(Verb::Ask(Asking::Settled(..))) => Reply::Read(Ok(value)),
            _ => Reply::Answer(Ok(value.expect("a fact read whole has a value"))),
        };
        self.task_mut(id).state = State::Resume(reply);
        self.ready(id);
    }

    /// The step of a barrier with no choice and no freeze left: the read of
    /// a hole's settled value inside it whose hole leads to no value, the
    /// earliest in the text, answers that it is open, "not proved" to a
    /// decider (Machine.v `reads_open`). It comes after every freeze, whose
    /// readers propagate and may still give the hole a value. False where
    /// there is none.
    pub(crate) fn answer_open(&mut self, barrier: SpaceId) -> bool {
        let open = self.tasks_within(barrier).into_iter().filter(|id| {
            let State::Perform(Verb::Ask(Asking::Settled(_, hole))) = self.task(*id).state else {
                return false;
            };
            self.chain(self.task(*id).space)
                .into_iter()
                .find(|space| {
                    !matches!(self.space(*space).kind, SpaceKind::Round { .. })
                        && self.made_here(*space, Fact::Made(hole.cell()))
                })
                .is_some_and(|space| {
                    self.within(space, barrier) && self.settled_value(space, hole.cell()).is_none()
                })
        });
        let Some(earliest) = open.reduce(|least, other| {
            let (a, b) = (self.task(other), self.task(least));
            let earlier = self.earlier(a.context.place, b.context.place)
                || (self.names.same_place(a.context.place, b.context.place)
                    && self.earlier(self.space(a.space).name, self.space(b.space).name));
            if earlier { other } else { least }
        }) else {
            return false;
        };
        self.answer_total(earliest, None);
        true
    }

    /// A layer's value of `fact` changed: where a space froze it, it is
    /// checked once the step is done.
    pub(crate) fn note_written(&mut self, fact: Fact) {
        if self.freezers.contains_key(&fact) {
            self.written.push(fact);
        }
    }

    /// The facts written in the step, against what each space that froze
    /// them holds: where one moved, the run ends at the fault (Machine.v
    /// `moved_frozen`, `faulted`).
    pub(crate) fn check_frozen(&mut self) {
        while let Some(fact) = self.written.pop() {
            let freezers = self.freezers.get(&fact).cloned().unwrap_or_default();
            for space in freezers {
                if let Some(fault) = self.moved_frozen_in(space, fact) {
                    self.written.clear();
                    self.fault = Some(fault);
                    return;
                }
            }
        }
    }

    /// Where `space` froze `fact` and no longer sees it at the value it
    /// froze, the fault.
    fn moved_frozen_in(&self, space: SpaceId, fact: Fact) -> Option<Fault> {
        let frozen = self.spaces.get(space)?;
        let (_, value) = frozen.frozen.iter().find(|(of, _)| *of == fact)?;
        if self.held_whole(space, fact) == Some(*value) {
            return None;
        }
        let written_in = self
            .chain(space)
            .into_iter()
            .find(|outer| {
                self.space(*outer)
                    .layer
                    .get(fact)
                    .is_some_and(|held| !self.at_least(fact, held, *value))
            })
            .unwrap_or(space);
        Some(Fault::Moved {
            fact,
            frozen_in: frozen.name,
            written_in: self.space(written_in).name,
        })
    }

    /// The fault the run ended at, where it ended at one.
    pub fn fault(&self) -> Option<Fault> {
        self.fault
    }

    /// The replacements against Machine.v's scans: each space's frozen
    /// facts are among its fact's freezers, none has moved but at a fault,
    /// and, where the queue is empty, the fact a space would freeze from
    /// its list of readers, and the readers it would answer, are those it
    /// would find among every task inside it. And the law a fact read whole
    /// is declared with, on each value a layer holds of it: the value it
    /// starts from is the join's identity.
    pub(crate) fn audit_freezing(&self) -> Result<(), String> {
        for space in self.spaces.ids() {
            for (fact, value) in self.space(space).layer.entries() {
                if let Some(start) = self.whole(fact)
                    && self.improve(fact, start, value) != Some(value)
                {
                    return Err(format!(
                        "{fact:?} starts from {start:?}, which joined with {value:?} is no {value:?}"
                    ));
                }
            }
            for (fact, _) in &self.space(space).frozen {
                if !self
                    .freezers
                    .get(fact)
                    .is_some_and(|freezers| freezers.contains(&space))
                {
                    return Err(format!("{space:?} froze {fact:?} and is no freezer of it"));
                }
                if self.fault.is_none()
                    && let Some(fault) = self.moved_frozen_in(space, *fact)
                {
                    return Err(format!("a frozen fact moved with no fault: {fault:?}"));
                }
            }
        }
        if self.runnable.is_empty() {
            for id in self.tasks.ids() {
                if let Some((space, _)) = self.freezer_of(id)
                    && !self.space(space).whole_readers.contains(&id)
                {
                    return Err(format!(
                        "{id:?} waits to read whole what {space:?} freezes, and is not listed there"
                    ));
                }
            }
        }
        Ok(())
    }
}
