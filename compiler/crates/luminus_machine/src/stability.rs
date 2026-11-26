//! Stability and a group's decision (`Engine.v`, "stability", "a group's
//! own steps", `group_decision`), read of a block once for all its groups
//! (`Census`).
//!
//! **Stable.** A group is stable for a home where nothing inside it can
//! step and nothing outside the home can still wake a task inside it
//! (`stable_in`). Whether a task's wait is written inside a home grows as
//! the home grows: a target is made inside every group around both the
//! task and a maker of it. So each task has the innermost depth of its
//! chain from which every home is one it is stable for (`steady`): none
//! where it can step, or waits on nothing that stays; every depth where it
//! answers a group, opens a candidate, waits for ever, or is in a failed
//! group. A group's script is read the same way. A group is stable for a
//! home where the least of these over everything inside it is at least
//! the home's depth, so one walk of the block from its innermost groups
//! out reads every group's stability, each task and each layer once.
//!
//! **Settled.** A group is settled where it is stable and no group inside
//! it is ready: stable, with a step of its own or a barrier's decision.
//! The same walk carries that out, and with it what a group's own step
//! reads of what is inside it: whether anything is, the choices left, the
//! earliest candidate an attempt of it opens (`own_step`).
//!
//! Time: a census of a block, each of its tasks read once (its step, its
//! targets, each with the makers of a hole or the tries of the block)
//! until its group's steadiness is none, and each of its groups once (its
//! script, from the equations told since the last census and the sides
//! left, `Store::script_holes`; and its own step). Space: an entry for
//! each group of the block.

use luminus_rules::engine::{Posing, Rules};
use luminus_rules::{Hole, Runs};
use luminus_structures::Map;

use crate::engine::{At, Engine, Target};
use crate::groups::{Decision, GroupKind, OwnStep};
use crate::reading::taken_back;
use crate::store::{GroupIndex, Kind};
use crate::tasks::{Frame, Origin, Program, RoundEnd};

/// From which depth of its chain every home is one a task, a script or a
/// group is stable for: none for no home.
type Steady = Option<usize>;

/// Every home: what can no longer be woken.
const ALWAYS: Steady = Some(usize::MAX);

/// What a census reads of one group.
#[derive(Clone, Default)]
struct Read {
    /// The tasks in the group itself.
    tasks: Vec<u32>,
    /// Whether a task in it or inside it can step.
    moving: bool,
    /// The least steadiness of everything inside it, itself included.
    steady: Steady,
    /// How many tasks are inside it, its own included.
    tasks_inside: usize,
    /// Whether a choice is left in it or inside it.
    choices_inside: bool,
    /// The earliest task that opens a candidate whose attempt it is.
    opener: Option<u32>,
    stable: bool,
    /// Whether a group strictly inside it is stable.
    stable_inside: bool,
    /// Whether it is ready: stable, with a step of its own or, a barrier
    /// that has not failed, a decision of a barrier.
    ready: bool,
    /// Whether a group strictly inside it is ready.
    ready_inside: bool,
    /// Of a stable trial whose body answered, whether a task inside it
    /// reads a class that holds a value, which its barrier answers before
    /// it is kept (`reads_first`).
    reads_first: bool,
    decision: Option<Decision>,
}

/// What every decision of a block reads, gathered once (`stable_in`,
/// `settled`, `group_decision`).
pub(crate) struct Census {
    block: u32,
    groups: Reads,
}

/// What a census reads of each group of the block, held for the groups
/// that are: a group's read is found by its place in the store, through
/// a map, so a census costs the groups the block holds, never every
/// group it has opened.
#[derive(Default)]
struct Reads {
    slots: Map<GroupIndex, usize>,
    reads: Vec<Option<Read>>,
}

impl Reads {
    fn of(groups: &[GroupIndex]) -> Reads {
        let mut slots = Map::new();
        for (slot, group) in groups.iter().enumerate() {
            slots.insert(*group, slot);
        }
        Reads {
            slots,
            reads: vec![Some(Read::default()); groups.len()],
        }
    }

    fn slot(&self, group: GroupIndex) -> usize {
        *self.slots.get(&group).expect("a group the census reads")
    }

    fn get(&self, group: GroupIndex) -> Option<&Read> {
        self.reads[self.slot(group)].as_ref()
    }

    fn get_mut(&mut self, group: GroupIndex) -> &mut Read {
        let slot = self.slot(group);
        self.reads[slot].as_mut().expect("a group")
    }

    fn take(&mut self, group: GroupIndex) -> Read {
        let slot = self.slot(group);
        self.reads[slot].take().expect("a group")
    }

    fn put(&mut self, group: GroupIndex, read: Read) {
        let slot = self.slot(group);
        self.reads[slot] = Some(read);
    }
}

impl Census {
    /// The groups of the block with a decision, each with it, by their
    /// place in the store.
    pub(crate) fn deciding(&self) -> impl Iterator<Item = (At, &Decision)> + '_ {
        let mut found: Vec<(At, &Decision)> = self
            .groups
            .slots
            .iter()
            .filter_map(|(group, slot)| {
                let decision = self.groups.reads[*slot].as_ref()?.decision.as_ref()?;
                let at = At {
                    block: self.block,
                    group: *group,
                };
                Some((at, decision))
            })
            .collect();
        found.sort_by_key(|(at, _)| at.group.0);
        found.into_iter()
    }
}

/// How many groups two chains share from the block's group in.
fn shared(one: &[GroupIndex], other: &[GroupIndex]) -> usize {
    one.iter().zip(other).take_while(|(a, b)| a == b).count()
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// The census of `block`: every group's stability, own step and
    /// decision, read from its innermost groups out.
    pub(crate) fn census(&self, block: u32) -> Census {
        let store = self.store(block);
        let work = &self.state.blocks[block as usize].work;
        if work.first().is_none_or(Option::is_none) {
            return Census {
                block,
                groups: Reads::default(),
            };
        }
        let order = store.subtree(store.block());
        let mut groups = Reads::of(&order);
        let tries: Vec<GroupIndex> = order
            .iter()
            .copied()
            .filter(|group| matches!(store.group(*group).kind, Kind::Block | Kind::Try))
            .collect();
        for (id, task) in self.state.tasks.iter().enumerate() {
            let Some(task) = task else { continue };
            if task.group.block != block {
                continue;
            }
            let id = u32::try_from(id).expect("fewer than 2^32 tasks");
            let read = groups.get_mut(task.group.group);
            read.tasks.push(id);
            if self.plan(id).is_some() {
                for level in store.group(task.group.group).chain.iter() {
                    groups.get_mut(*level).moving = true;
                }
            }
            if self.opener(task) {
                let attempt = store.attempt_of(task.group.group);
                let read = groups.get_mut(attempt);
                let earlier = read.opener.is_none_or(|other| {
                    self.name_order(&task.name, &self.task(other).name).is_lt()
                });
                if earlier {
                    read.opener = Some(id);
                }
            }
        }
        let started = self
            .state
            .tasks
            .iter()
            .flatten()
            .filter(|task| {
                crate::tasks::choice_run(task).is_some() || crate::tasks::reads_until(task)
            })
            .map(|task| task.group);
        for group in self
            .state
            .choices
            .iter()
            .map(|(group, _)| *group)
            .chain(started)
        {
            if group.block == block {
                for level in store.group(group.group).chain.iter() {
                    groups.get_mut(*level).choices_inside = true;
                }
            }
        }
        for group in order.iter().rev() {
            let at = At {
                block,
                group: *group,
            };
            let mut read = groups.take(*group);
            // a task that can step leaves its group and every group around
            // it unstable: what the others wait on is not read. Steadiness
            // is a least, and none is the least of all: once it is none,
            // nothing more is read for it
            let mut steady = if read.moving { None } else { ALWAYS };
            read.tasks_inside = read.tasks.len();
            for child in &store.group(*group).children {
                let inner = groups.get(*child).expect("a group inside");
                steady = steady.min(inner.steady);
                read.tasks_inside += inner.tasks_inside;
                read.stable_inside |= inner.stable || inner.stable_inside;
                read.ready_inside |= inner.ready || inner.ready_inside;
            }
            for id in &read.tasks {
                if steady.is_none() {
                    break;
                }
                steady = steady.min(self.task_steady(*id, &tries));
            }
            if steady.is_some() {
                steady = steady.min(self.script_steady(at));
            }
            read.steady = steady;
            read.stable = steady >= Some(store.depth(self.frame_of(at).group) - 1);
            read.reads_first = read.stable
                && matches!(self.work(at).kind, GroupKind::Trial(_))
                && matches!(self.work(at).main, Some(Ok(_)))
                && self.tasks_inside(&groups, &read, at).iter().any(|id| {
                    matches!(
                        self.reads_whole(at, self.task(*id)),
                        Some((_, Target::Hole(_)))
                    )
                });
            let own = self.own_step(at, &read);
            let barrier = !self.failed_at(at) && self.is_barrier(at);
            read.ready = read.stable && (own.is_some() || barrier);
            if read.stable && !read.ready_inside {
                read.decision = match own {
                    Some(step) => Some(Decision::Own(step)),
                    None if barrier => {
                        let inside = self.tasks_inside(&groups, &read, at);
                        self.barrier_step(at, &inside).map(Decision::Barrier)
                    }
                    None => None,
                };
            }
            groups.put(*group, read);
        }
        Census { block, groups }
    }

    /// The tasks inside `at`: its own, and those of each group inside it.
    fn tasks_inside(&self, groups: &Reads, read: &Read, at: At) -> Vec<u32> {
        let store = self.store(at.block);
        let mut inside = read.tasks.clone();
        for group in store.subtree(at.group).into_iter().skip(1) {
            if let Some(inner) = groups.get(group) {
                inside.extend_from_slice(&inner.tasks);
            }
        }
        inside
    }

    /// From which depth of `task`'s chain every home is one it is stable
    /// for (`stable_in`), where it cannot step.
    fn task_steady(&self, id: u32, tries: &[GroupIndex]) -> Steady {
        let task = self.task(id);
        if self.failed_at(task.group) {
            return ALWAYS;
        }
        if Self::answering(task)
            || self.opener(task)
            || Self::waits_for_ever(task)
            || self.ready_choice(task)
        {
            return ALWAYS;
        }
        let targets = self.waits_on(task);
        if targets.is_empty() {
            return None;
        }
        let each = targets
            .iter()
            .map(|target| self.written_inside(task.group, *target, tries));
        if self.wakes_on_any(id) {
            each.min().flatten()
        } else {
            each.max().flatten()
        }
    }

    /// From which depth of `at`'s chain every home holds `target`
    /// unwritten: made inside it, of a block that has left, or met by a
    /// conflict (`made_inside`, `has_left`, `conflicting_in`).
    fn written_inside(&self, at: At, target: Target, tries: &[GroupIndex]) -> Steady {
        if self.has_left(target) || self.conflicting_in(at, target) {
            return ALWAYS;
        }
        let store = self.store(at.block);
        let chain = &store.group(at.group).chain;
        let around = |groups: &mut dyn Iterator<Item = GroupIndex>| {
            groups
                .map(|group| shared(chain, &store.group(group).chain))
                .max()
                .filter(|count| *count > 0)
                .map(|count| count - 1)
        };
        match target {
            Target::Hole(hole) => {
                if self.reading.holes.block(hole) != at.block {
                    return None;
                }
                around(&mut store.makers(hole).iter().copied())
            }
            Target::Fact(fact) => {
                if self.owner(fact) != Some(at.block) {
                    return None;
                }
                around(&mut tries.iter().copied())
            }
        }
    }

    pub(crate) fn has_left(&self, target: Target) -> bool {
        match target {
            Target::Fact(fact) => self.owner(fact).is_some_and(|owner| self.gone(owner)),
            Target::Hole(_) => false,
        }
    }

    /// From which depth of `at`'s chain every home holds what `at` told of
    /// the holes made outside it: its script, each hole it waits on that
    /// the store around holds no value for, made inside the home
    /// (`script_of`), as the store keeps them (`Store::script_holes`).
    fn script_steady(&self, at: At) -> Steady {
        let store = self.store(at.block);
        let mut steady = ALWAYS;
        let holes = store.script_holes(&self.reading, at.group, |hole| {
            self.made_inside_hole(at, hole)
        });
        for hole in holes {
            steady = steady.min(self.written_inside(at, Target::Hole(hole), &[]));
            steady?;
        }
        steady
    }

    /// Whether `hole` is made in `at` or a group inside it.
    pub(crate) fn made_inside_hole(&self, at: At, hole: Hole) -> bool {
        self.reading.holes.block(hole) == at.block
            && self.store(at.block).made_inside(at.group, hole)
    }

    /// A round that cannot take its step yet (`deferring`): its answer
    /// does not settle it, and it is not stable alone or a group inside
    /// it is stable.
    fn deferring(&self, at: At, read: &Read) -> bool {
        let work = self.work(at);
        let GroupKind::Round {
            question, assumed, ..
        } = &work.kind
        else {
            return false;
        };
        let Some(answer) = work.main else {
            return true;
        };
        let throws = !matches!(
            self.round_end_of(*question, *assumed, answer),
            RoundEnd::Settles(Ok(_))
        );
        let alone = read.steady >= Some(self.store(at.block).depth(at.group) - 1);
        throws && !(alone && !read.stable_inside)
    }

    /// The step a settled group takes that reads only its own work, the
    /// first that applies (`own_step`), from what the census read of it.
    fn own_step(&self, at: At, read: &Read) -> Option<OwnStep> {
        if self.deferring(at, read) {
            return None;
        }
        if let Some(up) = self.up(at)
            && self.failed_at(up)
        {
            return None;
        }
        let store = self.store(at.block);
        let inside = !store.group(at.group).children.is_empty();
        let busy = read.tasks_inside > 0 || inside;
        let choices_left = read.choices_inside;
        if let Some(id) = read.opener {
            let Origin::Performing(action) = self.task(id).origin else {
                unreachable!("an opener is a choice's run")
            };
            return Some(OwnStep::Candidate(id, action));
        }
        if store.group(at.group).failed {
            return Some(OwnStep::End(Err(taken_back())));
        }
        // explaining, a group that kept a conflict ends refused once its
        // work settles, as running fails it at the conflict
        let kept_one = !store.layer(at.group).met_here.is_empty();
        let work = self.work(at);
        if matches!(work.kind, GroupKind::Block) {
            let answered = read.tasks.iter().copied().find(|id| {
                let task = self.task(*id);
                matches!(task.program, Program::Ret(_))
                    && matches!(task.stack.as_slice(), [Frame::Block(_)])
            });
            if let Some(id) = answered {
                if read.tasks_inside > 1 || inside || choices_left {
                    return None;
                }
                let Program::Ret(answer) = self.task(id).program else {
                    unreachable!("an answer")
                };
                return Some(OwnStep::Leave(
                    id,
                    if kept_one { Err(taken_back()) } else { answer },
                ));
            }
        }
        let answer = work.main?;
        match &work.kind {
            GroupKind::Trial(action) => match answer {
                Ok(value) => {
                    let holds = matches!(
                        self.posing(*action),
                        Some(Posing::Choice {
                            holds_to_end: true,
                            ..
                        })
                    );
                    (!(holds && choices_left && self.wrote(at)) && !read.reads_first)
                        .then_some(OwnStep::Keep(value))
                }
                Err(_) if self.state.awaiting.iter().any(|w| w.group == at) => {
                    Some(OwnStep::End(answer))
                }
                Err(refused) => Some(OwnStep::Unanswered(refused, *action)),
            },
            GroupKind::Round {
                question, assumed, ..
            } => Some(match self.round_end_of(*question, *assumed, answer) {
                RoundEnd::Settles(Ok(value)) => OwnStep::Keep(value),
                RoundEnd::Settles(answer) => OwnStep::End(answer),
                RoundEnd::Again(joined) => OwnStep::Again(*question, joined),
            }),
            _ => match answer {
                Ok(_) if kept_one => {
                    (!(busy || choices_left)).then_some(OwnStep::End(Err(taken_back())))
                }
                Ok(value) => (!(busy || choices_left)).then_some(OwnStep::Keep(value)),
                Err(_) => Some(OwnStep::End(answer)),
            },
        }
    }

    /// Whether `at` holds anything of its own: a tell, a fact, a hole made
    /// or decided, or an action posted (`wrote`).
    pub(crate) fn wrote(&self, at: At) -> bool {
        let layer = self.store(at.block).layer(at.group);
        !(layer.equations.is_empty()
            && layer.facts.is_empty()
            && layer.made.is_empty()
            && layer.decisions.is_empty()
            && layer.kept_makers.is_empty()
            && self.work(at).posted.is_empty())
    }

    /// Every group with a decision, each with it (`group_decision`),
    /// block by block (`decision_steps`).
    pub(crate) fn decisions(&self) -> Vec<(At, Decision)> {
        (0..self.state.blocks.len())
            .flat_map(|block| {
                let block = u32::try_from(block).expect("fewer than 2^32 blocks");
                self.census(block)
                    .deciding()
                    .map(|(at, decision)| (at, decision.clone()))
                    .collect::<Vec<_>>()
            })
            .collect()
    }
}
