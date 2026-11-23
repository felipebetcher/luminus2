//! Facts read whole (Machine.v `whole`, `held_whole`, `reads_whole`,
//! `to_freeze`, `answered`, `freeze`, `moved_frozen`, `faulted`).
//!
//! A fact can be listed read whole (`luminus_rules::Union`), with the
//! value it starts from: a set many rules add to. A `Final` read of it
//! that its value does not answer waits. A settled space answers it, as
//! the last step it takes before it refuses what is stuck, where no choice
//! of its attempt is left: it freezes the fact at what it holds, what was
//! told or else the value it starts from, and gives that value to every
//! task inside it that waits to read the fact. It does so for a fact told
//! on its line to its frame (`made_here`). Being
//! stable, nothing outside it can tell the fact or wake a task inside it,
//! so what it holds is what every order holds there (Kuper, Turon,
//! Krishnaswami and Newton, "Freeze after writing", POPL 2014). A round
//! never freezes. Of several such facts it freezes one, the least by the
//! order the language fixes of what they are (`freezing_order`), which no
//! numbering of a run reaches; the readers it answers may tell
//! the others before the space settles again.
//!
//! A write that then moves what the space sees of a frozen fact is a fault
//! of the language's rules, not a refusal of the program: a rule read the
//! total and fed it back. The run ends there (`Ending::Faulted`), naming
//! the fact, the space that froze it and the space whose layer moved it.
//! No attempt catches it. A write that moves nothing is nothing.
//!
//! In place of Machine.v's scans:
//! - A task that waits to read a whole fact is listed, as it is counted
//!   (`recount`), on each space that may freeze it for it: the spaces on
//!   its line out to the fact's maker that are told the fact on their line
//!   to their frame, but rounds. So a space finds its readers in its own
//!   list, and never looks at the tasks inside it. The list is pruned as
//!   it is read; a structure that moves a task (a trial opened, a space
//!   kept or given back) counts it anew, which lists it anew.
//! - Each fact keeps the spaces that froze it (`freezers`), and a tell that
//!   changes a layer notes the fact where one did; after each step the
//!   noted facts are checked against what their freezers hold. Only the
//!   spaces are read, so the memory of answers is unchanged
//!   (`moved_frozen_same`, `rules/Memory.v`).
//!
//! Time: O(d) to list a reader, d the spaces from it out to the fact's
//! maker; O(the readers listed on a space) where it settles with no choice
//! left; O(the freezes of the fact · d) for a tell that changes a layer of
//! a fact frozen somewhere, and nothing for any other tell.

use luminus_rules::Runs;
use luminus_rules::{Asking, Reply, Rules, ValueId, Verb};

use crate::memory::Event;
use crate::names::Place;
use crate::spaces::{Fact, SpaceKind};
use crate::task::{State, Wait};
use crate::{Machine, SpaceId, TaskId};

/// A write moved a fact a space froze: the fact, the space that froze it,
/// and the space whose layer holds what moved it, each by its name.
#[derive(Clone, Copy, Debug)]
pub struct Fault {
    pub fact: Fact,
    pub frozen_in: Place,
    pub written_in: Place,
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
            State::Perform(Verb::Ask(Asking::Settled(hole))) => self
                .settled_value(self.task(id).space, hole)
                .map(|_| Fact::Made(hole)),
            _ => None,
        }
    }

    /// The task, where it waits to read a whole fact, listed on each space
    /// that may freeze the fact for it: from its own out to the fact's
    /// maker, those told the fact on their line to their frame, but rounds.
    pub(crate) fn list_whole_reader(&mut self, id: TaskId) {
        let Some(fact) = self.whole_read(id) else {
            return;
        };
        let mut at = Some(self.task(id).space);
        let mut met = false;
        while let Some(space) = at {
            if self.made_here(space, fact) {
                met = true;
                if !matches!(self.space(space).kind, SpaceKind::Round { .. })
                    && !self.space(space).whole_readers.contains(&id)
                {
                    self.space_mut(space).whole_readers.insert(id);
                }
            } else if met {
                break;
            }
            at = self.space(space).around;
        }
    }

    /// The fact `space` may freeze for the task: the whole fact it waits
    /// to read, inside `space`, told on `space`'s line to its frame
    /// (Machine.v `reads_whole`).
    fn freezable(&self, space: SpaceId, id: TaskId) -> Option<Fact> {
        self.tasks.get(id)?;
        let fact = self.whole_read(id)?;
        (self.within(self.task(id).space, space) && self.made_here(space, fact)).then_some(fact)
    }

    /// Where a fact comes among those one space may freeze: by the order
    /// the language fixes of what the facts are (`Rules::freezing_order`),
    /// never by how a run numbered them. Only a block's fact is read
    /// whole, and those one space may freeze are of one block.
    fn freezing_order(&self, one: Fact, other: Fact) -> std::cmp::Ordering {
        match (one, other) {
            (
                Fact::Owned { kind, form, .. },
                Fact::Owned {
                    kind: other_kind,
                    form: other_form,
                    ..
                },
            ) => self
                .rules
                .freezing_order((kind, form), (other_kind, other_form)),
            // A block's facts before the holes, and of two holes the one
            // made at the earlier place: no two live holes were made at
            // one.
            (Fact::Owned { .. }, _) => std::cmp::Ordering::Less,
            (_, Fact::Owned { .. }) => std::cmp::Ordering::Greater,
            (Fact::Made(one), Fact::Made(other)) => {
                let at = |hole| {
                    self.makers_of(hole)
                        .iter()
                        .find_map(|maker| self.space(*maker).made_as.get(&hole))
                        .map(|made| made.at)
                };
                match (at(one), at(other)) {
                    (Some(one), Some(other)) if self.names.earlier(one, other) => {
                        std::cmp::Ordering::Less
                    }
                    (Some(one), Some(other)) if self.names.earlier(other, one) => {
                        std::cmp::Ordering::Greater
                    }
                    _ => std::cmp::Ordering::Equal,
                }
            }
            _ => unreachable!("only a block's fact or a hole is read whole"),
        }
    }

    /// Of the facts `readers` wait to read whole and `space` may freeze,
    /// the one it freezes first, with what it holds of it (Machine.v
    /// `to_freeze`).
    fn to_freeze_among(
        &self,
        space: SpaceId,
        readers: impl Iterator<Item = TaskId>,
    ) -> Option<(Fact, ValueId)> {
        readers
            .filter_map(|id| self.freezable(space, id))
            .filter_map(|fact| self.held_whole(space, fact).map(|value| (fact, value)))
            .min_by(|(one, _), (other, _)| self.freezing_order(*one, *other))
    }

    /// The step of a settled space before it refuses what is stuck: where
    /// no choice of its attempt is left, it freezes a fact tasks inside it
    /// wait to read whole, and answers them (Machine.v `freeze`). False
    /// where it has none to freeze.
    pub(crate) fn freeze(&mut self, space: SpaceId) -> bool {
        if self.has_choices(space) {
            return false;
        }
        let listed: Vec<TaskId> = self.space(space).whole_readers.iter().copied().collect();
        let mut readers = Vec::new();
        for id in listed {
            if self.freezable(space, id).is_some() {
                readers.push(id);
            } else {
                self.space_mut(space).whole_readers.remove(&id);
            }
        }
        let Some((fact, value)) = self.to_freeze_among(space, readers.iter().copied()) else {
            return false;
        };
        if !self.space(space).frozen.contains(&(fact, value)) {
            self.space_mut(space).frozen.push((fact, value));
            let freezers = self.freezers.entry(fact).or_default();
            if !freezers.contains(&space) {
                freezers.push(space);
            }
        }
        for id in readers {
            if self.freezable(space, id) == Some(fact) {
                self.space_mut(space).whole_readers.remove(&id);
                self.note(id, Event::Unkept);
                self.task_mut(id).state = State::Resume(Reply::Answer(Ok(value)));
                self.ready(id);
            }
        }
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
        Some(Fault {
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
            for space in self.spaces.ids() {
                if matches!(self.space(space).kind, SpaceKind::Round { .. }) {
                    continue;
                }
                let listed: Vec<TaskId> = self.space(space).whole_readers.iter().copied().collect();
                let inside = self.tasks_within(space);
                let answered = |readers: &[TaskId]| {
                    let frozen = self.to_freeze_among(space, readers.iter().copied());
                    let mut answered: Vec<TaskId> = readers
                        .iter()
                        .copied()
                        .filter(|id| {
                            frozen.is_some_and(|(fact, _)| self.freezable(space, *id) == Some(fact))
                        })
                        .collect();
                    answered.sort_by_key(|id| id.index());
                    answered.dedup();
                    (frozen, answered)
                };
                let (by_list, by_scan) = (answered(&listed), answered(&inside));
                if by_list != by_scan {
                    return Err(format!(
                        "{space:?} would freeze {by_list:?} by its readers, {by_scan:?} by its tasks"
                    ));
                }
            }
        }
        Ok(())
    }
}
