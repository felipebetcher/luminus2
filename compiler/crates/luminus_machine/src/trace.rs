//! The barrier prototype's trace, for the measure alone: which decision
//! at a barrier let each task go on, and, where a value frozen moved,
//! the step that moved it and the decision behind that step. Asked by
//! `LUMINUS_BARRIER_TRACE`; written to standard error.

use luminus_rules::Runs;
use luminus_rules::engine::Rules;

use crate::engine::{Engine, Target};
use crate::tasks::{Origin, Program};

/// What let a task go on: the barrier's number and the decision there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cause {
    /// The freeze of a target, by its index among those frozen at once.
    Freeze(u64, u32),
    Trial(u64),
    NotProved(u64),
}

#[derive(Clone, Default)]
pub(crate) struct Trace {
    /// The decision whose consequences the step being taken carries.
    pub(crate) tag_now: Option<Cause>,
    /// Each task's cause, by its place.
    pub(crate) tags: Vec<Option<Cause>>,
    /// Each target frozen, with the barrier and its index there.
    pub(crate) frozen: Vec<(Target, u64, u32)>,
    /// The step last taken: the task, its cause and what it did.
    pub(crate) last: Option<(u32, Option<Cause>, String)>,
    /// What barriers read: each task and group a census or a freeze
    /// walks, and each task `settling` walks.
    pub(crate) reads: std::cell::Cell<u64>,
}

pub(crate) fn asked() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LUMINUS_BARRIER_TRACE").is_some())
}

impl Trace {
    pub(crate) fn woken(&mut self, id: u32) {
        if !asked() {
            return;
        }
        let id = id as usize;
        if self.tags.len() <= id {
            self.tags.resize(id + 1, None);
        }
        if self.tag_now.is_some() {
            self.tags[id] = self.tag_now;
        }
    }

    pub(crate) fn read(&self, count: usize) {
        self.reads.set(self.reads.get() + count as u64);
    }

    fn tag(&self, id: u32) -> Option<Cause> {
        self.tags.get(id as usize).copied().flatten()
    }
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    pub(crate) fn trace_move(&mut self, id: u32) {
        if !asked() {
            return;
        }
        let tag = self.trace.tag(id);
        self.trace.tag_now = tag;
        let task = self.task(id);
        let origin = match task.origin {
            Origin::Own => "own".to_owned(),
            Origin::Performing(action) => format!("action at {:?}", self.place_of(action)),
            Origin::Equating(_) => "equation".to_owned(),
        };
        let what = match task.program {
            Program::Verb(luminus_rules::engine::Verb::Tell(_, hole, value)) => format!(
                "tell #{} ({}) := {}",
                luminus_rules::engine::number(hole),
                self.reading
                    .world
                    .trace_said(self.reading.holes.description(hole)),
                self.reading.world.trace_said(self.reading.value(value))
            ),
            Program::Verb(verb) => format!("{verb:?}"),
            Program::Ret(_) => "ret".to_owned(),
        };
        let said = format!(
            "{origin}, run at {:?}, {}",
            self.run_place(task),
            what.chars().take(400).collect::<String>()
        );
        self.trace.last = Some((id, tag, said));
    }

    pub(crate) fn trace_barrier(&mut self, cause: Cause) {
        if asked() {
            self.trace.tag_now = Some(cause);
        }
    }

    pub(crate) fn trace_frozen(&mut self, target: Target, barrier: u64, index: u32) {
        if asked() && !self.trace.frozen.iter().any(|(t, _, _)| *t == target) {
            self.trace.frozen.push((target, barrier, index));
        }
    }

    pub(crate) fn trace_fault(&self, fault: crate::Fault) {
        if !asked() {
            return;
        }
        let word = |target: Target| match target {
            Target::Hole(hole) => format!(
                "hole #{} ({})",
                luminus_rules::engine::number(hole),
                self.reading
                    .world
                    .trace_said(self.reading.holes.description(hole))
            ),
            Target::Fact(_) => "fact".to_owned(),
        };
        let moved: Vec<String> =
            self.trace
                .frozen
                .iter()
                .filter(|(target, _, _)| {
                    self.groups().into_iter().any(|at| {
                        self.work(at).frozen.iter().any(|(t, value)| {
                            t == target && self.frozen_now(at, *t) != Some(*value)
                        })
                    })
                })
                .map(|(target, barrier, index)| {
                    format!("{} frozen at {barrier}#{index}", word(*target))
                })
                .collect();
        eprintln!(
            "barrier-trace fault {fault:?}: moved [{}] by step {:?}; barriers {}",
            moved.join(", "),
            self.trace.last,
            self.counts.barriers
        );
    }
}
