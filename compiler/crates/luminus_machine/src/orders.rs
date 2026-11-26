//! Every order of a run, as the model's search takes them
//! (`scratchpad/proof/search/holes.ml`, the search): from a state, each
//! step enabled is taken from a copy of it, a state alike to one reached
//! is reached once, and what the model counts is counted over what is
//! left (`RUST.md`, the reference).
//!
//! **Alike.** A state's fingerprint reads what the search's reads and no
//! more (`fingerprint` there): its tasks, groups, waiters, choices, copies
//! set aside and verdicts as multisets; a layer by the value of each fact
//! and its equations by their closure, the pairs a tell met left out; a
//! group, a task and a frame by their names, never by their place in the
//! store or the state, which follow the order. A paused run is read by
//! the verb it waits on, where the model reads its continuation: a task's
//! replies are functions of thresholds, and its name says where in its run
//! it stands. A set of data the engine holds is ordered by the hash of
//! each datum, for the fingerprint alone: no step reads it.
//!
//! What is counted, each once over every state reached: the meetings a
//! task waits to ask (a tell's or a decision's hole and value in its
//! group), the runs of the equation by group and pair, the part holes made
//! by group; and the barriers' decisions, one for each state and each
//! group whose decision there is its barrier's.
//!
//! Time: for each state reached, a copy of it for each step enabled, and
//! its fingerprint, what it holds. Space: the states waiting to be read,
//! and a fingerprint for each state reached.

use std::hash::{DefaultHasher, Hash, Hasher};

use luminus_rules::engine::{Posed, Rules, ValueId};
use luminus_rules::{Hole, Runs};
use luminus_structures::{Map, Set};

use crate::engine::{At, Engine, Move, Name, State};
use crate::groups::{Aside, Decision, GroupKind, Saved, Work};
use crate::language::Language;
use crate::store::{Group, GroupIndex};
use crate::tasks::{Frame, Origin, Program, Task, Waiter};

/// What a run of every order reached.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Reached {
    /// The states, alike states one.
    pub states: u64,
    /// The meetings asked, each group, hole and value once.
    pub meetings: u64,
    /// The runs of the language's equation, each group and pair once.
    pub equations: u64,
    /// The part holes made, each group and hole once.
    pub parts: u64,
    /// The barriers' decisions, one for each state and group.
    pub barriers: u64,
    /// The limit of states was reached: the counts are of a part.
    pub cut: bool,
}

/// A hash of `value`.
fn hashed(value: impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// A hash of a multiset: of its items' hashes, sorted.
fn multiset(mut items: Vec<u64>) -> u64 {
    items.sort_unstable();
    hashed(items)
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// Every step enabled in the state (`labelled_steps`): the fault the
    /// state holds, else each task's step and each group's decision.
    pub(crate) fn every_move(&self) -> Vec<Move> {
        if self.state.faulted.is_some() {
            return Vec::new();
        }
        if self.fault_now().is_some() {
            return vec![Move::Fault];
        }
        let mut moves: Vec<Move> = self
            .task_ids()
            .into_iter()
            .filter(|id| self.plan(*id).is_some())
            .map(Move::Task)
            .collect();
        moves.extend(
            self.decisions()
                .into_iter()
                .map(|(at, decision)| Move::Group(at, decision)),
        );
        moves
    }

    /// A copy of the state, its runs copied in the listing's tables.
    pub(crate) fn copy_state(&mut self) -> State<crate::engine::Words<'w, W, R>> {
        let tasks = (0..self.state.tasks.len())
            .map(|id| {
                self.state.tasks[id]
                    .clone()
                    .map(|task| self.copy_task(&task))
            })
            .collect();
        let awaiting = (0..self.state.awaiting.len())
            .map(|index| {
                let waiter = self.state.awaiting[index].clone();
                Waiter {
                    task: self.copy_task(&waiter.task),
                    ..waiter
                }
            })
            .collect();
        let aside = (0..self.state.aside.len())
            .map(|index| {
                let taken = self.state.aside.remove(index);
                let copy = self.copy_aside(&taken);
                self.state.aside.insert(index, taken);
                copy
            })
            .collect();
        State {
            blocks: self.state.blocks.clone(),
            root: self.state.root.clone(),
            tasks,
            free: self.state.free.clone(),
            ready: self.state.ready.clone(),
            able: self.state.able.clone(),
            waits: self.state.waits.clone(),
            awaiting,
            choices: self.state.choices.clone(),
            aside,
            faulted: self.state.faulted,
            suspects: self.state.suspects.clone(),
        }
    }

    /// The state's runs given back to the listing's tables.
    pub(crate) fn drop_state(&mut self, state: State<crate::engine::Words<'w, W, R>>) {
        for task in state.tasks.into_iter().flatten() {
            self.drop_task(task);
        }
        for waiter in state.awaiting {
            self.drop_task(waiter.task);
        }
        for aside in state.aside {
            self.drop_aside(aside);
        }
    }

    /// Where a check is due (`checks.rs`): a barrier's decision at `at`,
    /// taken again on the tasks inside it in the reverse order, reaches a
    /// state alike to the one the decision reaches (`fingerprint`), as the
    /// search checks of every barrier of the model (`alike_steps_alike
    /// (every list reversed) the barrier's step`). Panics where the two
    /// part: the decision reads the order of its tasks. Cost: two copies
    /// of the state and two fingerprints.
    pub(crate) fn check_barrier_order(&mut self, at: At, decision: &Decision) {
        if !self.check_due() || !matches!(decision, Decision::Barrier(_)) {
            return;
        }
        let mut inside: Vec<u32> = self
            .task_ids()
            .into_iter()
            .filter(|id| self.within(self.task(*id).group, at))
            .collect();
        inside.reverse();
        let reversed = self
            .barrier_step(at, &inside)
            .expect("a barrier decides on its tasks in any order");
        let kept = (self.steps, self.checks, self.counts, self.drawn);
        let one = self.decided_on_a_copy(at, decision.clone());
        let other = self.decided_on_a_copy(at, Decision::Barrier(reversed));
        (self.steps, self.checks, self.counts, self.drawn) = kept;
        assert_eq!(
            one, other,
            "the barrier of a group decides apart on its tasks reversed: its decision reads their order"
        );
    }

    /// The fingerprint of the state `decision` at `at` leaves, taken on a
    /// copy; the state is left as it was.
    fn decided_on_a_copy(&mut self, at: At, decision: Decision) -> u64 {
        let copy = self.copy_state();
        let own = std::mem::replace(&mut self.state, copy);
        self.decide_group(at, decision);
        self.after_tells();
        self.step_ends();
        let print = self.fingerprint();
        let done = std::mem::replace(&mut self.state, own);
        self.drop_state(done);
        print
    }

    /// Every order from the state, at most `cap` states, with what the
    /// model counts. The state is left as it was.
    pub(crate) fn every_order(&mut self, cap: u64) -> Reached {
        let (steps, checks, counts, drawn) = (self.steps, self.checks, self.counts, self.drawn);
        let start = self.copy_state();
        let own = std::mem::replace(&mut self.state, start);
        let mut waiting: Vec<State<crate::engine::Words<'w, W, R>>> = Vec::new();
        let mut seen: Set<u64> = Set::new();
        let mut meetings: Set<(Name, ValueId, ValueId, bool)> = Set::new();
        let mut equations: Set<(Name, ValueId, ValueId)> = Set::new();
        let mut parts: Set<(Name, Hole)> = Set::new();
        let mut reached = Reached::default();
        loop {
            let print = self.fingerprint();
            if seen.insert(print) {
                if seen.len() as u64 > cap {
                    reached.cut = true;
                    break;
                }
                self.count_state(&mut meetings, &mut equations, &mut parts, &mut reached);
                for chosen in self.every_move() {
                    let copy = self.copy_state();
                    let here = std::mem::replace(&mut self.state, copy);
                    self.take(chosen);
                    waiting.push(std::mem::replace(&mut self.state, here));
                }
            }
            let Some(next) = waiting.pop() else {
                break;
            };
            let done = std::mem::replace(&mut self.state, next);
            self.drop_state(done);
        }
        for state in waiting {
            self.drop_state(state);
        }
        let done = std::mem::replace(&mut self.state, own);
        self.drop_state(done);
        (self.steps, self.checks, self.counts, self.drawn) = (steps, checks, counts, drawn);
        reached.states = seen.len() as u64;
        reached.meetings = meetings.len() as u64;
        reached.equations = equations.len() as u64;
        reached.parts = parts.len() as u64;
        reached
    }

    /// What the model counts of the state (`count_state`).
    fn count_state(
        &self,
        meetings: &mut Set<(Name, ValueId, ValueId, bool)>,
        equations: &mut Set<(Name, ValueId, ValueId)>,
        parts: &mut Set<(Name, Hole)>,
        reached: &mut Reached,
    ) {
        for id in self.task_ids() {
            let task = self.task(id);
            let gid = self.work(task.group).gid.clone();
            match task.program {
                Program::Verb(luminus_rules::engine::Verb::Tell(_, hole, value)) => {
                    meetings.insert((gid.clone(), self.reading.hole_value(hole), value, false));
                }
                Program::Verb(luminus_rules::engine::Verb::Decide(_, decided, value)) => {
                    meetings.insert((
                        gid.clone(),
                        self.reading.hole_value(decided.hole()),
                        value,
                        true,
                    ));
                }
                _ => {}
            }
            if let Some((one, other)) = crate::tasks::equation_run(&task.stack) {
                equations.insert((gid, one, other));
            }
        }
        for at in self.groups() {
            let gid = &self.work(at).gid;
            for hole in self.store(at.block).layer(at.group).made.iter() {
                if hole.decided().is_none() && !self.reading.opened(*hole) {
                    parts.insert((gid.clone(), *hole));
                }
            }
        }
        if self.state.faulted.is_none() && self.fault_now().is_none() {
            for block in 0..self.state.blocks.len() {
                let census = self.census(u32::try_from(block).expect("fewer than 2^32 blocks"));
                let barriers = census
                    .deciding()
                    .filter(|(_, decision)| matches!(decision, crate::groups::Decision::Barrier(_)))
                    .count();
                reached.barriers += barriers as u64;
            }
        }
    }

    // ------------------------------------------------------------ the fingerprint

    /// The state's fingerprint: equal for two states the search takes as
    /// alike.
    pub(crate) fn fingerprint(&self) -> u64 {
        let tasks = multiset(
            self.state
                .tasks
                .iter()
                .flatten()
                .map(|task| self.task_key(task))
                .collect(),
        );
        let groups = multiset(
            self.groups()
                .into_iter()
                .map(|at| {
                    let store = self.store(at.block);
                    self.group_key(store.group(at.group), self.work(at), self.up_gid(at))
                })
                .collect(),
        );
        let awaiting = multiset(
            self.state
                .awaiting
                .iter()
                .map(|w| self.waiter_key(w))
                .collect(),
        );
        let choices = multiset(
            self.state
                .choices
                .iter()
                .map(|(at, action)| hashed((&self.work(*at).gid, action)))
                .collect(),
        );
        let aside = multiset(self.state.aside.iter().map(|a| self.aside_key(a)).collect());
        let verdicts: Vec<_> = self.state.blocks.iter().map(|b| b.verdict).collect();
        hashed((
            tasks,
            groups,
            awaiting,
            choices,
            aside,
            verdicts,
            self.state.faulted,
        ))
    }

    fn up_gid(&self, at: At) -> Option<Name> {
        self.up(at).map(|up| self.work(up).gid.clone())
    }

    fn gid_of(&self, at: At) -> Name {
        if self.exists(at) {
            self.work(at).gid.clone()
        } else {
            Name::none()
        }
    }

    fn origin_key(origin: Origin) -> u64 {
        match origin {
            Origin::Own => hashed(0_u8),
            Origin::Performing(action) => hashed((1_u8, action)),
            Origin::Equating(about) => hashed((2_u8, about)),
        }
    }

    fn task_key(&self, task: &Task) -> u64 {
        let program = match task.program {
            Program::Verb(verb) => hashed((0_u8, verb)),
            Program::Ret(answer) => hashed((1_u8, answer)),
        };
        let stack: Vec<u64> = task
            .stack
            .iter()
            .map(|frame| self.frame_key(frame))
            .collect();
        hashed((
            program,
            stack,
            &task.asked,
            self.gid_of(task.group),
            &task.name,
            task.works_for,
            Self::origin_key(task.origin),
        ))
    }

    fn frame_key(&self, frame: &Frame) -> u64 {
        match frame {
            Frame::Back { asker, asked, name } => hashed((0_u8, asker.is_some(), asked, name)),
            Frame::Round {
                question,
                assumed,
                asker,
                asked,
                name,
                mark,
            } => hashed((1_u8, question, assumed, asker.is_some(), asked, name, mark)),
            Frame::Main(at) => hashed((2_u8, self.gid_of(*at))),
            Frame::Require(question, answer) => hashed((3_u8, question, answer)),
            Frame::Equation {
                one,
                other,
                about,
                kept,
            } => hashed((4_u8, one, other, about, kept)),
            Frame::Action => hashed(5_u8),
            Frame::Block(block) => hashed((6_u8, block)),
            Frame::Choice(action) => hashed((7_u8, action)),
            Frame::KnownBy { until, asked, .. } => hashed((8_u8, until, asked)),
        }
    }

    fn waiter_key(&self, waiter: &Waiter) -> u64 {
        hashed((
            self.gid_of(waiter.group),
            self.task_key(&waiter.task),
            waiter.resumes == crate::tasks::Resumes::Ended,
        ))
    }

    fn kind_key(kind: &GroupKind) -> u64 {
        match kind {
            GroupKind::Block => hashed(0_u8),
            GroupKind::Try => hashed(1_u8),
            GroupKind::Frame => hashed(2_u8),
            GroupKind::Trial(action) => hashed((3_u8, action)),
            GroupKind::Round {
                question,
                assumed,
                start,
            } => hashed((
                4_u8,
                question,
                assumed,
                &start.asked,
                start.works_for,
                Self::origin_key(start.origin),
                &start.name,
            )),
        }
    }

    /// A group by its name and what its layer holds: each fact's value,
    /// its equations by their closure and its decisions.
    fn group_key(
        &self,
        group: &Group<crate::engine::Words<'w, W, R>>,
        work: &Work,
        up: Option<Name>,
    ) -> u64 {
        let layer = &group.layer;
        let facts = multiset(layer.facts.iter().map(|(f, v)| hashed((f, v))).collect());
        let mut classes: Map<ValueId, Vec<u64>> = Map::new();
        for (value, root) in layer.own.members() {
            classes.entry(root).or_default().push(hashed(value));
        }
        let closure = multiset(classes.into_values().map(multiset).collect());
        let decisions = multiset(
            layer
                .equations
                .iter()
                .filter(|e| e.by_rule)
                .map(|e| multiset(vec![hashed(e.one), hashed(e.other)]))
                .collect::<Set<u64>>()
                .into_iter()
                .collect(),
        );
        let made = multiset(layer.made.iter().map(hashed).collect());
        let posted = multiset(work.posted.iter().map(hashed).collect());
        let main = if group.failed { None } else { Some(work.main) };
        let frozen = multiset(work.frozen.iter().map(hashed).collect());
        let kept_makers = multiset(layer.kept_makers.iter().map(hashed).collect());
        hashed((
            (&work.gid, up, Self::kind_key(&work.kind), work.opened_at),
            (facts, closure, decisions, made, posted),
            ((group.failed, main), &work.ends, frozen, kept_makers),
        ))
    }

    /// The key of a copy set aside, with the copies set aside inside it,
    /// however deep: a loop over them, each after those inside it.
    fn aside_key(&self, aside: &Aside<crate::engine::Words<'w, W, R>>) -> u64 {
        // each copy with the one it is inside, each after it
        let mut all: Vec<(&Aside<_>, Option<usize>)> = vec![(aside, None)];
        let mut next = 0;
        while next < all.len() {
            let outer = all[next].0;
            all.extend(outer.saved.asides.iter().map(|inner| (inner, Some(next))));
            next += 1;
        }
        let mut inside: Vec<Vec<u64>> = vec![Vec::new(); all.len()];
        let mut key = 0;
        for index in (0..all.len()).rev() {
            let (aside, outer) = all[index];
            let found = self.saved_key(aside, std::mem::take(&mut inside[index]));
            match outer {
                Some(outer) => inside[outer].push(found),
                None => key = found,
            }
        }
        key
    }

    /// The key of a copy set aside, the keys of those inside it given.
    fn saved_key(&self, aside: &Aside<crate::engine::Words<'w, W, R>>, inside: Vec<u64>) -> u64 {
        let saved: &Saved<_> = &aside.saved;
        let gids: Map<GroupIndex, Name> = saved
            .groups
            .iter()
            .map(|(index, _, work)| (*index, work.gid.clone()))
            .collect();
        let up_of = |group: &Group<_>| {
            group.up.map(|up| match gids.get(&up) {
                Some(gid) => gid.clone(),
                None => self.gid_of(At {
                    block: aside.trial.block,
                    group: up,
                }),
            })
        };
        hashed((
            self.gid_of(aside.trial),
            multiset(saved.tasks.iter().map(|t| self.task_key(t)).collect()),
            multiset(
                saved
                    .groups
                    .iter()
                    .map(|(_, group, work)| self.group_key(group, work, up_of(group)))
                    .collect(),
            ),
            multiset(saved.waiters.iter().map(|w| self.waiter_key(w)).collect()),
            multiset(
                saved
                    .choices
                    .iter()
                    .map(|(at, action): &(At, Posed)| hashed((self.gid_of(*at), action)))
                    .collect(),
            ),
            multiset(inside),
        ))
    }
}
