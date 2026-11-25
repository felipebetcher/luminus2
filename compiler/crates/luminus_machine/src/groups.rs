//! Groups and barriers (`Engine.v`, "a group ends", "keeping a group",
//! "trials", "a barrier's decision").
//!
//! A group's layer is its store's (`store.rs`); what the engine keeps of it
//! beside is its `Work`: its name, what it is, where its opener's run
//! stands, the actions posted in it, what its body came to and where, and
//! what it froze at a barrier.
//!
//! **A barrier's decision.** A settled group (`stability.rs`) takes its
//! own step, else, where it is a barrier, one decision (`barrier_step`):
//! the least choice opens its trial; else every read at a barrier is
//! frozen; else the least settled read of an open hole answers "not
//! proved"; else the stuck groups at the least place are refused, at once.
//!
//! **Trials.** A trial takes everything inside its frame and sets a copy
//! aside (`Aside`): the tasks with their frames copied, the groups of the
//! store with their layers, the waiters, the choices and the copies set
//! aside inside. Failed, it is cleared and the copy given back, each group
//! of it told its layer again over the store as it is (`given_back`).
//!
//! Time: keeping a group, what its layer holds told into the group around,
//! and the views of what moves built again; ending one, what is inside it;
//! a trial, a copy of what is inside its frame. A barrier's decision reads
//! the choices and the tasks inside it, and for each read of a head of a
//! class with no head, the equations' runs of its block (`settling`).

use luminus_rules::engine::{Answer, Owned, Posed, Posing, Reply, Rules, ValueId, Verb};
use luminus_rules::{Place, Refusal, Runs};

use crate::engine::{At, Engine, Name, Target, Words};
use crate::explanation::{Met, Sources, Subject, Waited};
use crate::language::Language;
use crate::reading::taken_back;
use crate::store::{Group, GroupIndex, Kind};
use crate::tasks::{Frame, Origin, Program, Run, Task, Waiter};

/// What a group is (`Engine.v`, `kind`), Root aside.
#[derive(Clone, Debug)]
pub(crate) enum GroupKind {
    Block,
    Try,
    Frame,
    Trial(Posed),
    Round {
        question: Posed,
        assumed: ValueId,
        start: RoundStart,
    },
}

/// What a round's body starts again from: the questions open above it,
/// the block, what started its run, and its name.
#[derive(Clone, Debug)]
pub(crate) struct RoundStart {
    pub(crate) asked: Vec<(Posed, Option<ValueId>)>,
    pub(crate) works_for: u32,
    pub(crate) origin: Origin,
    pub(crate) name: Name,
    pub(crate) depends: Sources,
}

/// What the engine keeps of a group beside its layer.
#[derive(Clone, Debug)]
pub(crate) struct Work {
    pub(crate) gid: Name,
    pub(crate) kind: GroupKind,
    pub(crate) opened_at: Option<Place>,
    pub(crate) posted: Vec<Posed>,
    /// What its body came to; a failed group's outcome is its store's.
    pub(crate) main: Option<Answer>,
    pub(crate) ends: Name,
    pub(crate) frozen: Vec<(Target, ValueId)>,
}

impl Work {
    pub(crate) fn new(gid: Name, kind: GroupKind, opened_at: Option<Place>) -> Work {
        Work {
            gid,
            kind,
            opened_at,
            posted: Vec::new(),
            main: None,
            ends: Name(Vec::new()),
            frozen: Vec::new(),
        }
    }
}

/// What a trial took from its frame, to give back where it fails
/// (`Engine.v`, `saved`).
pub(crate) struct Saved<L: Language> {
    pub(crate) tasks: Vec<Task>,
    pub(crate) groups: Vec<(GroupIndex, Group<L>, Work)>,
    pub(crate) waiters: Vec<Waiter>,
    pub(crate) choices: Vec<(At, Posed)>,
    pub(crate) asides: Vec<Aside<L>>,
}

/// A trial's copy set aside (`Engine.v`, `set_aside`).
pub(crate) struct Aside<L: Language> {
    pub(crate) trial: At,
    pub(crate) saved: Saved<L>,
}

/// A group's own step (`own_step`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum OwnStep {
    /// The earliest candidate an attempt of a choice's run opens.
    Candidate(u32, Posed),
    End(Answer),
    /// A block whose question answered leaves.
    Leave(u32, Answer),
    Keep(ValueId),
    /// A choice's run that found no answer, with no attempt waiting: its
    /// refusal.
    Unanswered(Refusal, Posed),
    Again(Posed, ValueId),
}

/// A barrier's decision (`barrier_step`).
#[derive(Clone, Debug)]
pub(crate) enum BarrierStep {
    Trial(At, Posed),
    Freeze(Vec<(At, Target)>),
    NotProved(u32),
    Refuse(Vec<At>),
}

/// A group's decision (`group_decision`).
#[derive(Clone, Debug)]
pub(crate) enum Decision {
    Own(OwnStep),
    Barrier(BarrierStep),
}

fn placed_lt(one: Option<Place>, other: Option<Place>) -> bool {
    match (one, other) {
        (Some(a), Some(b)) => a < b,
        (Some(_), None) => true,
        _ => false,
    }
}

fn placed_eq(one: Option<Place>, other: Option<Place>) -> bool {
    !placed_lt(one, other) && !placed_lt(other, one)
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// A group opened inside `up`.
    pub(crate) fn open_group(&mut self, up: At, kind: Kind, work: Work) -> At {
        let group = self.state.blocks[up.block as usize]
            .store
            .open(up.group, kind);
        let slots = &mut self.state.blocks[up.block as usize].work;
        if slots.len() <= group.0 as usize {
            slots.resize_with(group.0 as usize + 1, || None);
        }
        slots[group.0 as usize] = Some(work);
        At {
            block: up.block,
            group,
        }
    }

    // ------------------------------------------------------------ a group ends

    /// `at` and everything inside it gone (`cleared`). Explaining, the
    /// conflicts kept in them are read through the store first, and kept
    /// in the group around, or given to the block.
    fn cleared(&mut self, at: At) {
        let read = self.read_before_clearing(at);
        let up = self.store(at.block).group(at.group).up;
        for id in self.task_ids() {
            if self.within(self.task(id).group, at) {
                self.end_task(id);
            }
        }
        let awaiting = std::mem::take(&mut self.state.awaiting);
        for waiter in awaiting {
            if waiter.group == at || !self.within(waiter.task.group, at) {
                self.state.awaiting.push(waiter);
            } else {
                self.drop_task(waiter.task);
            }
        }
        let choices = std::mem::take(&mut self.state.choices);
        self.state.choices = choices
            .into_iter()
            .filter(|(group, _)| !self.within(*group, at))
            .collect();
        let asides = std::mem::take(&mut self.state.aside);
        for aside in asides {
            if self.within(aside.trial, at) {
                self.drop_aside(aside);
            } else {
                self.state.aside.push(aside);
            }
        }
        let gone = self.store(at.block).subtree(at.group);
        for group in gone {
            self.state.blocks[at.block as usize].work[group.0 as usize] = None;
        }
        self.state.blocks[at.block as usize].store.clear(at.group);
        self.keep_read(at, up, read);
    }

    /// The frames a copy set aside holds given back, with those of the
    /// copies set aside inside it, however deep.
    pub(crate) fn drop_aside(&mut self, aside: Aside<Words<'w, W, R>>) {
        let mut todo = vec![aside];
        while let Some(aside) = todo.pop() {
            let Saved {
                tasks,
                waiters,
                asides,
                ..
            } = aside.saved;
            for task in tasks {
                self.drop_task(task);
            }
            for waiter in waiters {
                self.drop_task(waiter.task);
            }
            todo.extend(asides);
        }
    }

    /// A copy of a copy set aside, its runs copied in the listing's
    /// tables, with the copies set aside inside it, however deep: each
    /// copied alone, then put in the copy it is inside.
    pub(crate) fn copy_aside(&mut self, aside: &Aside<Words<'w, W, R>>) -> Aside<Words<'w, W, R>> {
        let mut all: Vec<(&Aside<_>, Option<usize>)> = vec![(aside, None)];
        let mut next = 0;
        while next < all.len() {
            let outer = all[next].0;
            all.extend(outer.saved.asides.iter().map(|inner| (inner, Some(next))));
            next += 1;
        }
        let mut copies: Vec<Option<Aside<_>>> = Vec::with_capacity(all.len());
        for (aside, _) in &all {
            let saved = &aside.saved;
            let tasks = saved.tasks.iter().map(|t| self.copy_task(t)).collect();
            let waiters = saved
                .waiters
                .iter()
                .map(|w| Waiter {
                    task: self.copy_task(&w.task),
                    ..w.clone()
                })
                .collect();
            copies.push(Some(Aside {
                trial: aside.trial,
                saved: Saved {
                    tasks,
                    groups: saved.groups.clone(),
                    waiters,
                    choices: saved.choices.clone(),
                    asides: Vec::new(),
                },
            }));
        }
        // each copy into the one it is inside, the last first
        for index in (1..all.len()).rev() {
            let copy = copies[index].take().expect("a copy not put yet");
            let outer = all[index].1.expect("a copy inside another");
            copies[outer]
                .as_mut()
                .expect("a copy around")
                .saved
                .asides
                .insert(0, copy);
        }
        copies[0].take().expect("the copy asked for")
    }

    /// The run waiting for `at` takes up `answer`, at `name` where one is
    /// given (`resume`).
    fn resume(&mut self, at: At, answer: Answer, name: Option<Name>) {
        let Some(found) = self.state.awaiting.iter().position(|w| w.group == at) else {
            return;
        };
        let waiter = self.state.awaiting.remove(found);
        let mut task = waiter.task;
        let reply = match waiter.resumes {
            crate::tasks::Resumes::Ended => Reply::Ended(answer),
            crate::tasks::Resumes::Answer => Reply::Answer(answer),
        };
        let (program, run) = self.continue_with(task.run.take(), reply);
        task.program = program;
        task.run = run;
        if let Some(name) = name {
            task.name = name;
        }
        self.add_task(task);
    }

    /// `at` ends with `answer`: cleared, a block's verdict written, what a
    /// trial took given back, and the run waiting for it resumed (`ended`).
    pub(crate) fn ended(&mut self, at: At, answer: Answer) {
        let block = matches!(self.work(at).kind, GroupKind::Block);
        let aside = self
            .state
            .aside
            .iter()
            .position(|a| a.trial == at)
            .map(|found| self.state.aside.remove(found));
        self.cleared(at);
        if block {
            self.state.blocks[at.block as usize].verdict = Some(answer);
        }
        if let Some(aside) = aside {
            self.give_back(at.block, aside.saved);
        }
        self.resume(at, answer, None);
    }

    /// What a failed trial took put back, each group told its layer again
    /// over the store as it is, from the outside in (`given_back`).
    fn give_back(&mut self, block: u32, saved: Saved<Words<'w, W, R>>) {
        let Saved {
            tasks,
            groups,
            waiters,
            choices,
            asides,
        } = saved;
        for task in tasks {
            self.add_task(task);
        }
        let mut order = Vec::new();
        let mut layers = Vec::new();
        for (index, group, work) in groups {
            let slots = &mut self.state.blocks[block as usize].work;
            if slots.len() <= index.0 as usize {
                slots.resize_with(index.0 as usize + 1, || None);
            }
            slots[index.0 as usize] = Some(work);
            order.push(index);
            layers.push((index, group));
        }
        {
            let (reading, store) = self.split(block);
            store.reinstate(reading, layers);
        }
        self.state.awaiting.extend(waiters);
        self.state.choices.extend(choices);
        self.state.aside.extend(asides);
        // what the copy read and froze meets what was told around its
        // frame while the trial was open: a fault may read it
        self.state.suspects.block(block);
        for index in order {
            let at = At {
                block,
                group: index,
            };
            let root = std::mem::take(&mut self.state.root);
            let (reading, store) = self.split(block);
            let (equations, facts) = store.empty_layer(reading, index);
            let mut clash = None;
            for (fact, value, from) in facts {
                if !store.told_in(reading, &root, index, fact, value, from) {
                    clash = Some((fact, from));
                    break;
                }
            }
            match clash {
                None => {
                    for equality in equations {
                        store.keep_equation(reading, index, index, equality);
                    }
                }
                Some((fact, from)) => store.clashed(at.group, fact, from),
            }
            self.state.root = root;
        }
        self.wake_block(block);
    }

    /// Every task of `block` taken up again: its groups moved.
    fn wake_block(&mut self, block: u32) {
        for id in self.task_ids() {
            if self.task(id).group.block == block {
                self.wake_task(id);
            }
        }
    }

    /// Everything inside `from` moved inside `into` (`rehomed`): the groups
    /// just inside it, its tasks, the tasks waiting for its groups, and its
    /// choices. What moved is taken up again.
    fn rehomed(&mut self, from: At, into: At) {
        let children: Vec<GroupIndex> = self
            .store(from.block)
            .group(from.group)
            .children
            .iter()
            .copied()
            .filter(|g| *g != into.group)
            .collect();
        for child in children {
            let (reading, store) = self.split(from.block);
            store.rehome(reading, child, into.group);
        }
        for id in self.task_ids() {
            if self.task(id).group == from {
                self.task_mut(id).group = into;
            }
        }
        for waiter in &mut self.state.awaiting {
            if waiter.task.group == from {
                waiter.task.group = into;
            }
        }
        for (group, _) in &mut self.state.choices {
            if *group == from {
                *group = into;
            }
        }
        self.wake_block(from.block);
    }

    /// `at` kept with `value`: its layer joined into the group around, what
    /// it made and posted, and what is still inside it moved there
    /// (`keep`). Where a join refuses, the group around meets the conflict.
    fn keep(&mut self, at: At, value: ValueId) {
        let up = self.up(at).expect("a group kept is inside another");
        let block = at.block;
        let root = std::mem::take(&mut self.state.root);
        let layer = self.store(block).layer(at.group);
        let facts: Vec<(Owned, ValueId, Sources)> = layer
            .facts
            .iter()
            .map(|(f, v)| {
                (
                    *f,
                    *v,
                    layer.told_by.get(f).copied().unwrap_or(Sources::NONE),
                )
            })
            .collect();
        let mut clash = None;
        {
            let (reading, store) = self.split(block);
            for (fact, told, from) in facts {
                if !store.told_in(reading, &root, up.group, fact, told, from) {
                    clash = Some((fact, from));
                    break;
                }
            }
        }
        self.state.root = root;
        if let Some((fact, from)) = clash {
            return self.state.blocks[block as usize]
                .store
                .clashed(up.group, fact, from);
        }
        {
            let (reading, store) = self.split(block);
            let layer = store.layer(at.group);
            let marks: Vec<_> = layer
                .made
                .iter()
                .copied()
                .filter(|hole| reading.opened(*hole))
                .chain(layer.kept_makers.iter().copied())
                .collect();
            let equations = layer.equations.clone();
            let made: Vec<_> = layer.made.iter().copied().collect();
            let equated: Vec<_> = layer.equated.iter().copied().collect();
            store.layer_mut(up.group).kept_makers.extend(marks);
            let met_here = std::mem::take(&mut store.layer_mut(at.group).met_here);
            store.layer_mut(up.group).met_here.extend(met_here);
            for equality in equations {
                store.keep_equation(reading, up.group, at.group, equality);
            }
            store.layer_mut(up.group).equated.extend(equated);
            for hole in made {
                store.made_in(reading, up.group, hole);
            }
        }
        let posted = self.work(at).posted.clone();
        for action in posted {
            if !self.work(up).posted.contains(&action) {
                self.work_mut(up).posted.push(action);
            }
        }
        self.rehomed(at, up);
        let resumes_at = match self.work(at).kind {
            GroupKind::Frame | GroupKind::Try => Some(self.work(at).ends.clone()),
            _ => None,
        };
        if let Some(found) = self.state.aside.iter().position(|a| a.trial == at) {
            let aside = self.state.aside.remove(found);
            self.drop_aside(aside);
        }
        self.state.blocks[block as usize].work[at.group.0 as usize] = None;
        self.state.blocks[block as usize].store.clear(at.group);
        self.resume(at, Ok(value), resumes_at);
    }

    /// A block leaves with its answer (`leave`). One that answers joins
    /// its facts into Root, each read through its own store and given as
    /// a value alone, and its work is discarded; where Root refuses a fact,
    /// the block meets the conflict and leaves no verdict. One refused
    /// gives nothing: it ends as any group refused.
    pub(crate) fn leave(&mut self, at: At, block: u32, answer: Answer) {
        let Ok(value) = answer else {
            return self.ended(at, answer);
        };
        let store = self.store(at.block);
        let settle = |value: ValueId| store.value_settled(&self.reading, at.group, value);
        let answers_values = match self.posing(self.state.blocks[block as usize].posed) {
            Some(Posing::Question { answer, .. }) => self.reading.solution == Some(answer),
            _ => false,
        };
        let answer = Ok(if answers_values { settle(value) } else { value });
        let layer = store.layer(at.group);
        let given: Vec<(Owned, ValueId, Sources)> = layer
            .facts
            .iter()
            .map(|(fact, value)| {
                let value = self.reading.fact_settled(*fact, *value, &settle);
                let from = layer.told_by.get(fact).copied().unwrap_or(Sources::NONE);
                (*fact, value, from)
            })
            .collect();
        let mut root = self.state.root.clone();
        for (fact, value, from) in &given {
            let joined = match root.get(fact) {
                None => Some(*value),
                Some(held) => self.reading.fact_join(*fact, *held, *value),
            };
            match joined {
                Some(joined) => {
                    root.insert(*fact, joined);
                }
                None => {
                    return self.state.blocks[at.block as usize]
                        .store
                        .clashed(at.group, *fact, *from);
                }
            }
        }
        self.cleared(at);
        self.state.root = root;
        self.state.blocks[block as usize].verdict = Some(answer);
        for (fact, _, _) in given {
            self.root_changed(fact);
            self.clash_inside_root(fact);
        }
    }

    /// Root's `fact` changed: each group of a block whose view now clashes
    /// meets the conflict (`told_in` at Root). Root holds values alone, so
    /// the conflict comes from nothing it was told.
    fn clash_inside_root(&mut self, fact: Owned) {
        for block in 0..self.state.blocks.len() {
            let block = u32::try_from(block).expect("fewer than 2^32 blocks");
            let holders: Vec<GroupIndex> = self.store(block).holders(fact).to_vec();
            for group in holders {
                let at = At { block, group };
                if !self.exists(at) || self.failed_at(at) {
                    continue;
                }
                let store = self.store(block);
                let clashed = !store.marked(group, Subject::Fact(fact), |_| true)
                    && store.view_join(&self.reading, &self.state.root, group, fact)
                        == crate::store::Held::Clashed;
                if clashed {
                    let store = &mut self.state.blocks[block as usize].store;
                    store.clashed(group, fact, Sources::NONE);
                }
            }
        }
    }

    /// A round whose answer moved: cleared, and the next starts from the
    /// joined answer (`again`).
    fn again(&mut self, at: At, question: Posed, joined: ValueId) {
        let up = self.up(at).expect("a round is inside a group");
        let work = self.work(at).clone();
        let GroupKind::Round { start, .. } = work.kind else {
            unreachable!("a round")
        };
        let mut asked = start.asked.clone();
        asked.push((question, Some(joined)));
        let place = asked
            .iter()
            .rev()
            .find_map(|(q, _)| self.place_of(*q))
            .or_else(|| match start.origin {
                Origin::Performing(action) => self.place_of(action),
                _ => None,
            });
        self.cleared(at);
        let group = self.open_group(
            up,
            Kind::Round,
            Work::new(
                work.gid,
                GroupKind::Round {
                    question,
                    assumed: joined,
                    start,
                },
                place,
            ),
        );
        for waiter in &mut self.state.awaiting {
            if waiter.group == at {
                waiter.group = group;
            }
        }
        self.start_round(group, question, joined);
    }

    // ------------------------------------------------------------ trials

    /// A trial named `gid` opened in `at` for the choice `action`: it takes
    /// what is inside `at` and sets a copy aside (`opened_trial`).
    fn opened_trial(&mut self, at: At, gid: Name, action: Posed) -> At {
        let mut tasks = Vec::new();
        for id in self.task_ids() {
            if self.within(self.task(id).group, at) {
                let task = self.task(id).clone();
                tasks.push(self.copy_task(&task));
            }
        }
        let groups = self
            .store(at.block)
            .copy_inside(at.group)
            .into_iter()
            .map(|(index, group)| {
                let work = self
                    .work(At {
                        block: at.block,
                        group: index,
                    })
                    .clone();
                (index, group, work)
            })
            .collect();
        let mut waiters = Vec::new();
        for index in 0..self.state.awaiting.len() {
            if self.strictly(self.state.awaiting[index].group, at) {
                let waiter = self.state.awaiting[index].clone();
                waiters.push(Waiter {
                    task: self.copy_task(&waiter.task),
                    ..waiter
                });
            }
        }
        let choices = self
            .state
            .choices
            .iter()
            .filter(|(group, _)| self.within(*group, at))
            .copied()
            .collect();
        let mut asides = Vec::new();
        let inside: Vec<usize> = (0..self.state.aside.len())
            .filter(|index| self.strictly(self.state.aside[*index].trial, at))
            .collect();
        for index in inside {
            let taken = self.state.aside.remove(index);
            asides.push(self.copy_aside(&taken));
            self.state.aside.insert(index, taken);
        }
        let place = self.place_of(action);
        let trial = self.open_group(
            at,
            Kind::Trial,
            Work::new(gid, GroupKind::Trial(action), place),
        );
        self.rehomed(at, trial);
        self.state.aside.push(Aside {
            trial,
            saved: Saved {
                tasks,
                groups,
                waiters,
                choices,
                asides,
            },
        });
        trial
    }

    /// The trial of the choice `action` posted in `at`: the choice's run is
    /// its body (`open_trial`).
    fn open_trial(&mut self, at: At, action: Posed) {
        if let Some(found) = self
            .state
            .choices
            .iter()
            .position(|(group, chosen)| *group == at && *chosen == action)
        {
            self.state.choices.remove(found);
        }
        let gid = self.work(at).gid.under(5);
        let depends = self.state.blocks[at.block as usize]
            .store
            .after_conflicts(at.group);
        let trial = self.opened_trial(at, gid.clone(), action);
        let (program, run) = self.start_rule(action);
        self.add_task(Task {
            program,
            run,
            stack: vec![Frame::Main(trial)],
            asked: Vec::new(),
            group: trial,
            name: gid.under(0),
            works_for: at.block,
            origin: Origin::Performing(action),
            depends,
        });
    }

    /// An attempt of a choice's run, at `id`: a trial in the attempt's
    /// group, which the attempt waits for (`open_candidate`).
    fn open_candidate(&mut self, id: u32, action: Posed) {
        let task = self.take_task(id);
        let gid = task.name.advance();
        let run = task.run.expect("an attempt is a run's");
        let copy = self.copy_run(run);
        let trial = self.opened_trial(task.group, gid.clone(), action);
        let (program, body) = self.take_up(
            Run {
                frame: run.frame,
                rule: None,
            },
            Reply::Run,
        );
        self.add_task(Task {
            program,
            run: body,
            stack: vec![Frame::Main(trial)],
            asked: task.asked.clone(),
            group: trial,
            name: gid.under(0),
            works_for: task.works_for,
            origin: task.origin,
            depends: task.depends,
        });
        self.state.awaiting.push(Waiter {
            group: trial,
            task: Task {
                run: Some(copy),
                name: gid.advance(),
                ..task
            },
            resumes: crate::tasks::Resumes::Ended,
        });
    }

    // ------------------------------------------------------------ a barrier's decision

    pub(crate) fn is_barrier(&self, at: At) -> bool {
        matches!(
            self.work(at).kind,
            GroupKind::Try | GroupKind::Block | GroupKind::Trial(_)
        )
    }

    fn stage_of(&self, action: Posed) -> u32 {
        match self.posing(action) {
            Some(Posing::Choice { stage, .. }) => stage.0,
            _ => 0,
        }
    }

    /// The order of choices: the least stage, then the earliest place, then
    /// the order by structure (`choice_before`).
    fn choice_before(&self, one: Posed, other: Posed) -> bool {
        let (a, b) = (self.stage_of(one), self.stage_of(other));
        if a != b {
            return a < b;
        }
        let (p, q) = (self.place_of(one), self.place_of(other));
        placed_lt(p, q)
            || (placed_eq(p, q)
                && one.kind() == other.kind()
                && self.reading.compare_choices(one, other) == std::cmp::Ordering::Less)
    }

    /// What `task`, inside `at`, waits to read at a barrier, with the group
    /// that answers it (`reads_whole`).
    fn reads_whole(&self, at: At, task: &Task) -> Option<(At, Target)> {
        let answering = |target: Target| {
            self.chain(task.group)
                .into_iter()
                .find(|y| {
                    self.within(*y, at)
                        && self.store(y.block).group(y.group).kind != Kind::Round
                        && match target {
                            Target::Hole(hole) => self.store(y.block).made_around(y.group, hole),
                            Target::Fact(fact) => self.takes_tell(*y, fact),
                        }
                })
                .map(|y| (y, target))
        };
        match task.program {
            Program::Verb(Verb::WholeValue(_, fact)) => {
                self.reading.rules.least(fact.kind())?;
                answering(Target::Fact(fact))
            }
            Program::Verb(Verb::SettledValue(_, hole)) => {
                let (y, target) = answering(Target::Hole(hole))?;
                self.store(y.block)
                    .settled_value(&self.reading, y.group, hole)
                    .map(|_| (y, target))
            }
            Program::Verb(Verb::Head(hole) | Verb::HeadOfEither(hole, _)) => {
                let value = self.reading.hole_value(hole);
                let summary =
                    self.store(task.group.block)
                        .summary(&self.reading, task.group.group, value);
                (summary.values > 0
                    && summary.heads[0].is_none()
                    && (crate::barrier_takes("unsettled") || !self.settling(task.group, value)))
                .then(|| answering(Target::Hole(hole)))
                .flatten()
            }
            _ => None,
        }
    }

    /// Whether an equation's run on `at`'s chain, in no failed group, has
    /// a member of `value`'s class in `at`'s view, and may yet tell the
    /// class a head (`settling`).
    fn settling(&self, at: At, value: ValueId) -> bool {
        let chain = self.chain(at);
        let store = self.store(at.block);
        self.trace.read(self.state.tasks.len());
        self.state.tasks.iter().flatten().any(|task| {
            chain.contains(&task.group)
                && !self.failed_at(task.group)
                && crate::tasks::equation_run(&task.stack).is_some_and(|(one, other)| {
                    store.same_class(at.group, one, value)
                        || store.same_class(at.group, other, value)
                })
        })
    }

    /// What `at` holds of `target` to freeze it at (`frozen_now`).
    pub(crate) fn frozen_now(&self, at: At, target: Target) -> Option<ValueId> {
        match target {
            Target::Hole(hole) => self
                .store(at.block)
                .settled_value(&self.reading, at.group, hole),
            Target::Fact(fact) => self
                .held(at, fact)
                .or_else(|| self.reading.rules.least(fact.kind())),
        }
    }

    /// `at` freezes `target` at what it holds, and every reader inside it
    /// reads it (`freeze`).
    fn freeze(&mut self, at: At, target: Target) {
        let Some(value) = self.frozen_now(at, target) else {
            return;
        };
        // pinned: a value read by head at a barrier stays what that read
        // saw; a value told the class after meets it by the language's
        // equation, which refuses where they do not convert
        let pinned = crate::barrier_takes("pin")
            && matches!(target, Target::Hole(_))
            && self.task_ids().into_iter().all(|id| {
                let task = self.task(id);
                !self.within(task.group, at)
                    || !matches!(
                        (task.program, target),
                        (Program::Verb(Verb::SettledValue(_, hole)), Target::Hole(frozen)) if hole == frozen
                    )
            });
        if !pinned && !self.work(at).frozen.iter().any(|(t, _)| *t == target) {
            self.work_mut(at).frozen.push((target, value));
        }
        self.trace.read(self.state.tasks.len());
        for id in self.task_ids() {
            let task = self.task(id);
            if !self.within(task.group, at) {
                continue;
            }
            let reply = match (task.program, target) {
                (Program::Verb(Verb::WholeValue(_, fact)), Target::Fact(frozen))
                    if fact == frozen =>
                {
                    Reply::Value(value)
                }
                (Program::Verb(Verb::SettledValue(_, hole)), Target::Hole(frozen))
                    if hole == frozen =>
                {
                    Reply::Settled(Some(self.reading.value(value)))
                }
                (Program::Verb(Verb::Head(hole)), Target::Hole(frozen)) if hole == frozen => {
                    Reply::Datum(self.reading.value(value))
                }
                (Program::Verb(Verb::HeadOfEither(hole, _)), Target::Hole(frozen))
                    if hole == frozen =>
                {
                    Reply::Either(hole, self.reading.value(value))
                }
                _ => continue,
            };
            self.read_after_conflicts(id, at);
            self.goes_on(id, reply);
            self.wake_task(id);
        }
    }

    /// A settled read of a hole that leads to no value (`reads_open`).
    fn reads_open(&self, at: At, task: &Task) -> bool {
        let Program::Verb(Verb::SettledValue(_, hole)) = task.program else {
            return false;
        };
        crate::tasks::equation_run(&task.stack).is_none()
            && self.chain(task.group).into_iter().any(|y| {
                let store = self.store(y.block);
                self.within(y, at)
                    && store.group(y.group).kind != Kind::Round
                    && store.made_around(y.group, hole)
                    && store.settled_value(&self.reading, y.group, hole).is_none()
            })
    }

    /// Whether the class of `target` the task at `id` reads holds a
    /// decided hole its rule has not decided yet: a teller of the class
    /// is promised (`promised`).
    pub(crate) fn promised(&self, id: u32, target: Target) -> bool {
        let Target::Hole(hole) = target else {
            return false;
        };
        let at = self.task(id).group;
        let store = self.store(at.block);
        let mut parts = Vec::new();
        store
            .class_members(at.group, self.reading.hole_value(hole))
            .into_iter()
            .any(|member| match self.reading.shape(member, &mut parts) {
                crate::language::Shape::Hole(found) => found
                    .decided()
                    .is_some_and(|decided| store.decision_of(at.group, decided.hole()).is_none()),
                _ => false,
            })
    }

    fn run_before(&self, one: &Task, other: &Task) -> bool {
        let (p, q) = (self.run_place(one), self.run_place(other));
        let action = |task: &Task| match task.origin {
            Origin::Performing(action) => Some(action),
            _ => None,
        };
        placed_lt(p, q)
            || (placed_eq(p, q)
                && match (action(one), action(other)) {
                    (Some(x), Some(y)) => {
                        x.kind() == y.kind()
                            && self.reading.compare_choices(x, y) == std::cmp::Ordering::Less
                    }
                    (Some(_), None) => true,
                    _ => false,
                })
    }

    /// The groups a stuck `at` refuses: those inside it with nothing open
    /// inside, a trial counted whole; or `at` itself (`stuck_inside`).
    fn stuck_inside(&self, at: At) -> Vec<At> {
        if self.through(at) {
            return vec![at];
        }
        let inner: Vec<At> = self
            .groups()
            .into_iter()
            .filter(|h| self.strictly(*h, at))
            .collect();
        let found: Vec<At> = inner
            .iter()
            .copied()
            .filter(|h| {
                let hidden = inner
                    .iter()
                    .any(|x| self.through(*x) && self.strictly(*h, *x));
                let leaf = self.through(*h) || !inner.iter().any(|x| self.strictly(*x, *h));
                leaf && !hidden
            })
            .collect();
        if found.is_empty() { vec![at] } else { found }
    }

    /// Every stuck group at the least place, refused at once
    /// (`refuse_stuck`).
    fn refuse_stuck(&mut self, groups: Vec<At>) {
        let opened = |at: At| self.work(at).opened_at;
        let Some(first) = groups.iter().copied().reduce(|least, at| {
            if placed_lt(opened(at), opened(least)) {
                at
            } else {
                least
            }
        }) else {
            return;
        };
        let place = opened(first);
        let at_least: Vec<At> = groups
            .into_iter()
            .filter(|at| placed_eq(opened(*at), place))
            .collect();
        for at in at_least {
            if !self.exists(at) {
                continue;
            }
            if self.store(at.block).explained(at.group) {
                let waited = self.waited(at);
                let store = &mut self.state.blocks[at.block as usize].store;
                let after = store.after_conflicts(at.group);
                store.met_conflict(at.group, Met::Stuck(waited), after, None);
            }
            self.ended(at, Err(taken_back()));
        }
    }

    /// What the tasks inside `at` wait on, each once, in the order of
    /// targets (`waited`).
    fn waited(&self, at: At) -> Vec<Waited<Owned, luminus_rules::Hole>> {
        let mut targets: Vec<Target> = Vec::new();
        for task in self.state.tasks.iter().flatten() {
            if self.within(task.group, at) {
                for target in self.waits_on(task) {
                    if !targets.contains(&target) {
                        targets.push(target);
                    }
                }
            }
        }
        targets.sort_by(|one, other| {
            if self.target_before(*one, *other) {
                std::cmp::Ordering::Less
            } else if self.target_before(*other, *one) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        targets
            .into_iter()
            .map(|target| match target {
                Target::Fact(fact) => Waited::Fact(fact),
                Target::Hole(hole) => Waited::Hole(hole),
            })
            .collect()
    }

    /// The decision of a settled barrier, the first that applies
    /// (`barrier_step`), the tasks inside it `inside`.
    pub(crate) fn barrier_step(&self, at: At, inside: &[u32]) -> Option<BarrierStep> {
        let least = self
            .state
            .choices
            .iter()
            .copied()
            .filter(|(group, _)| self.within(*group, at))
            .reduce(|least, choice| {
                if self.choice_before(choice.1, least.1) {
                    choice
                } else {
                    least
                }
            });
        if let Some((group, action)) = least {
            return Some(BarrierStep::Trial(group, action));
        }
        let reads: Vec<(u32, At, Target)> = inside
            .iter()
            .filter_map(|id| {
                self.reads_whole(at, self.task(*id))
                    .map(|(group, target)| (*id, group, target))
            })
            .collect();
        if crate::trace::asked()
            && std::env::var("LUMINUS_BARRIER_TRACE").is_ok_and(|said| said == "reads")
        {
            for read in &reads {
                let task = self.task(read.0);
                let hole = match read.2 {
                    Target::Hole(hole) => format!(
                        "#{} ({})",
                        luminus_rules::engine::number(hole),
                        self.reading
                            .world
                            .trace_said(self.reading.holes.description(hole))
                    ),
                    Target::Fact(_) => "a fact".to_owned(),
                };
                eprintln!(
                    "barrier-trace read at barrier {}: task {} {:?} at {:?}, hole {hole}, promised {}",
                    self.counts.barriers + 1,
                    read.0,
                    task.program,
                    self.run_place(task),
                    self.promised(read.0, read.2)
                );
            }
        }
        // a read of a class whose decided hole its rule has not decided
        // waits while a read of another class can be answered
        let reads = if crate::barrier_takes("promised")
            && reads.iter().any(|read| !self.promised(read.0, read.2))
        {
            reads
                .into_iter()
                .filter(|read| !self.promised(read.0, read.2))
                .collect()
        } else {
            reads
        };
        let frozen: Vec<(At, Target)> = reads
            .into_iter()
            .map(|(_, group, target)| (group, target))
            .collect();
        if !frozen.is_empty() {
            return Some(BarrierStep::Freeze(frozen));
        }
        let open = inside
            .iter()
            .copied()
            .filter(|id| self.reads_open(at, self.task(*id)))
            .reduce(|least, id| {
                if self.run_before(self.task(id), self.task(least)) {
                    id
                } else {
                    least
                }
            });
        if let Some(id) = open {
            return Some(BarrierStep::NotProved(id));
        }
        Some(BarrierStep::Refuse(self.stuck_inside(at)))
    }

    /// `decision` of `at` taken.
    pub(crate) fn decide_group(&mut self, at: At, decision: Decision) {
        match decision {
            Decision::Own(step) => match step {
                OwnStep::Candidate(id, action) => self.open_candidate(id, action),
                OwnStep::End(answer) => self.ended(at, answer),
                OwnStep::Leave(id, answer) => self.back_to(id, answer),
                OwnStep::Keep(value) => self.keep(at, value),
                OwnStep::Unanswered(refused, action) => {
                    let up = self.up(at).expect("a trial is inside a group");
                    self.ended(at, Err(refused));
                    self.met_conflict(up, Met::Unanswered { action, refused }, Sources::NONE, None);
                }
                OwnStep::Again(question, joined) => self.again(at, question, joined),
            },
            Decision::Barrier(step) => {
                self.counts.barriers += 1;
                let barrier = self.counts.barriers;
                match step {
                    BarrierStep::Trial(group, action) => {
                        self.trace_barrier(crate::trace::Cause::Trial(barrier));
                        self.open_trial(group, action);
                    }
                    BarrierStep::Freeze(frozen) => {
                        for (index, (group, target)) in frozen.into_iter().enumerate() {
                            let index = u32::try_from(index).expect("fewer than 2^32 reads");
                            self.trace_barrier(crate::trace::Cause::Freeze(barrier, index));
                            self.trace_frozen(target, barrier, index);
                            if self.exists(group) {
                                self.freeze(group, target);
                            }
                        }
                    }
                    BarrierStep::NotProved(id) => {
                        self.trace_barrier(crate::trace::Cause::NotProved(barrier));
                        let group = self.task(id).group;
                        self.read_after_conflicts(id, group);
                        self.goes_on(id, Reply::Settled(None));
                        self.wake_task(id);
                    }
                    BarrierStep::Refuse(groups) => self.refuse_stuck(groups),
                }
            }
        }
    }
}
