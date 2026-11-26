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
//! first every read of a class that holds a value is frozen; else the
//! least choice is taken, a choice posted, whose run starts, or a choice's
//! run ready to write, whose trial opens, or a choice's settled read of an
//! open hole answers "not proved" where no choice before that choice is
//! left; else what each other read at a barrier waits on is frozen; else
//! the least other settled read of an open hole answers "not proved";
//! else the stuck groups and the choices' runs still waiting at the least
//! place are refused or given up, at once.
//!
//! So a settled read has one meaning, which follows from its reader: what
//! the choices before it decided. A choice's run reads what the choices
//! before its own decided, the question "did a choice before mine decide
//! this hole?"; any other run, which is in no place of that order, reads
//! what every choice decided. The answer of an open hole moves nothing:
//! a later choice may still tell it, and the reader's own writes meet that
//! value by the equation.
//!
//! **Trials.** A trial is a level of the search: a choice that wrote. A
//! choice's run starts in the group the choice was posted in and reads
//! and waits there (`Frame::Choice`); its trial opens at its first write,
//! in the order of choices. A run that only reads changes nothing a later
//! choice or a later failure can rest on, so it takes no trial: a later
//! choice is not opened inside it, and a later failure does not give it
//! back. A run that answers having written nothing is taken with nothing
//! to keep; one that waits for ever is given up where its trial would have
//! been refused as stuck, with nothing to give back. A trial held to the
//! end holds only where it wrote (`own_step`).
//!
//! This is conflict-directed backjumping restricted to what the store
//! records without dependencies: a failure gives back the latest choice it
//! can rest on, and a choice that wrote nothing is in no failure's
//! conflict set. Prosser, "Hybrid algorithms for the constraint
//! satisfaction problem" (1993), as restated by Chen and van Beek,
//! "Conflict-directed backjumping revisited" (JAIR 14, 2001, section 2):
//! a dead end returns to the deepest variable in its conflict set.
//! Ginsberg, "Dynamic backtracking" (JAIR 1, 1993, sections 3 and 4):
//! the work after the culprit that does not rest on it need not be
//! erased, and (7.2.1) the culprit must be the latest of the set for the
//! search to stay complete. Marques-Silva and Sakallah, GRASP (CSE-TR-292-96,
//! section 3): the backtrack level is the deepest decision level among the
//! assignments the conflict rests on. A conflict set finer than "the
//! latest choice that wrote" needs what each write read, which only the
//! explanation keeps.
//!
//! A trial takes everything inside its frame and sets a copy aside
//! (`Aside`): the tasks with their frames copied, the groups of the store
//! with their layers, the waiters, the choices and the copies set aside
//! inside. Failed, it is cleared and the copy given back, each group of it
//! told its layer again over the store as it is (`given_back`).
//!
//! Time: keeping a group, what its layer holds told into the group around,
//! and the views of what moves built again; ending one, what is inside it;
//! a trial, a copy of what is inside its frame, once for each choice that
//! writes. A barrier's decision reads the choices and the tasks inside it.
//!
//! **A freeze is a fact of the view.** What a group froze is what every
//! read of it inside the group reads, whenever the read comes, before the
//! freeze or after it (`frozen_at`, `tasks.rs`, `frozen_read`): a freeze
//! answers no reader itself, it records and wakes them. So which reader a
//! barrier meets first, and the order of the targets it freezes, change
//! nothing. A value told its class after meets the frozen one by the
//! language's equation, which refuses where the two are not one; so no
//! read waits for a head an equation's run may yet tell, and a hole
//! frozen never moves. A group's freezes are a set: no read takes their
//! order. Cost: a lookup in each group of the chain, at each read.

use luminus_rules::engine::{Answer, Owned, Posed, Posing, Reply, Rules, ValueId, Verb};
use luminus_rules::{Place, Refusal, Runs, Until};
use luminus_structures::Map;

use crate::engine::{At, Engine, Name, Target, Words};
use crate::explanation::{ConflictOf, Met, Source, Sources, Subject, Waited};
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
    /// What it froze, each target once.
    pub(crate) frozen: Frozen,
}

/// What a group froze at a barrier (`Engine.v`, `frozen`): a set, found by
/// its target, so a read costs one lookup a group of its chain. A hole
/// frozen never moves; a fact read whole may, the fault `FedBack`, so the
/// facts are held apart, and the check of faults reads them alone.
#[derive(Clone, Default, Debug)]
pub(crate) struct Frozen {
    holes: Map<luminus_rules::Hole, ValueId>,
    pub(crate) facts: Map<Owned, ValueId>,
}

impl Frozen {
    pub(crate) fn get(&self, target: Target) -> Option<ValueId> {
        match target {
            Target::Hole(hole) => self.holes.get(&hole).copied(),
            Target::Fact(fact) => self.facts.get(&fact).copied(),
        }
    }

    fn insert(&mut self, target: Target, value: ValueId) {
        match target {
            Target::Hole(hole) => self.holes.insert(hole, value),
            Target::Fact(fact) => self.facts.insert(fact, value),
        };
    }

    pub(crate) fn len(&self) -> usize {
        self.holes.len() + self.facts.len()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (Target, ValueId)> + '_ {
        self.holes
            .iter()
            .map(|(hole, value)| (Target::Hole(*hole), *value))
            .chain(
                self.facts
                    .iter()
                    .map(|(fact, value)| (Target::Fact(*fact), *value)),
            )
    }
}

impl Work {
    pub(crate) fn new(gid: Name, kind: GroupKind, opened_at: Option<Place>) -> Work {
        Work {
            gid,
            kind,
            opened_at,
            posted: Vec::new(),
            main: None,
            ends: Name::none(),
            frozen: Frozen::default(),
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
    /// The least choice posted, whose run starts.
    Start(At, Posed),
    /// The least choice whose run is ready to write, whose trial opens.
    Open(u32),
    Freeze(Vec<(At, Target)>),
    /// The least frame, answered "not known" at its stage.
    NotKnown(u32, Until),
    /// The stuck groups and the waiting choices at the least place.
    Refuse(Vec<At>, Vec<u32>),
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
        let at = At {
            block: up.block,
            group,
        };
        if self.trace.is_some() {
            self.trace_opened(at, up);
        }
        at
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
        if self.trace.is_some() {
            self.trace_ended(at, answer);
        }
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
            let given_up = std::mem::take(&mut store.layer_mut(at.group).trials_given_up);
            store.layer_mut(up.group).trials_given_up.extend(given_up);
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
        // a choice held to the end is a search whose candidates the
        // language passes over: its trial leaves no cause (`cause_hole`)
        let holds_to_end = matches!(
            self.posing(action),
            Some(Posing::Choice {
                holds_to_end: true,
                ..
            })
        );
        let for_hole = match holds_to_end {
            true => None,
            false => self.reading.choice_hole(action),
        };
        self.state.blocks[at.block as usize]
            .store
            .group_mut(trial.group)
            .for_hole = for_hole;
        self.rehomed(at, trial);
        let depth = self
            .chain(trial)
            .into_iter()
            .filter(|y| matches!(self.work(*y).kind, GroupKind::Trial(_)))
            .count() as u64;
        self.counts.trials_opened += 1;
        self.counts.trial_depths += depth;
        self.counts.deepest_trial = self.counts.deepest_trial.max(depth);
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

    /// The choice `action` posted in `at` taken: its run starts there, and
    /// reads and waits there until its first write, where its trial is
    /// opened (`start_choice`).
    fn start_choice(&mut self, at: At, action: Posed) {
        if let Some(found) = self
            .state
            .choices
            .iter()
            .position(|(group, chosen)| *group == at && *chosen == action)
        {
            self.state.choices.remove(found);
        }
        let name = self.work(at).gid.under(1).under_action(action).under(0);
        let depends = self.state.blocks[at.block as usize]
            .store
            .after_conflicts(at.group);
        let (program, run) = self.start_rule(action);
        self.add_task(Task {
            program,
            run,
            stack: vec![Frame::Choice(action)],
            asked: Vec::new(),
            group: at,
            name,
            works_for: at.block,
            origin: Origin::Performing(action),
            depends,
        });
    }

    /// The trial of the choice whose run, at `id`, is ready to write: it
    /// takes what is inside the group the run is in, and the run goes on
    /// as its body (`open_trial`).
    fn open_trial(&mut self, id: u32) {
        let mut task = self.take_task(id);
        let Some(Frame::Choice(action)) = task.stack.first().cloned() else {
            unreachable!("a choice's run that has written nothing")
        };
        let gid = task.name.advance();
        let trial = self.opened_trial(task.group, gid.clone(), action);
        task.stack[0] = Frame::Main(trial);
        task.group = trial;
        task.name = gid.under(0);
        self.add_task(task);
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

    /// The stage a frame is answered at, and the choice it names where it
    /// names one: a fallback's stage is the listing's, and no choice holds
    /// it, nor the stage after every choice.
    fn until_stage(&self, until: Until) -> (u32, Option<Posed>) {
        match until {
            Until::Choice(action) => (self.stage_of(action), Some(action)),
            Until::Fallback(kind) => (
                self.reading
                    .rules
                    .fallback_stage(kind)
                    .expect("a frame names a kind of fallback the language lists")
                    .0,
                None,
            ),
            Until::EveryChoice => (luminus_rules::Stage::LAST.0, None),
        }
    }

    /// Two stages a frame or a choice names, as `choice_before` orders
    /// their actions: by stage, then, two choices of one stage, by place
    /// and structure. A fallback shares its stage with no other kind.
    fn named_before(&self, one: (u32, Option<Posed>), other: (u32, Option<Posed>)) -> bool {
        match (one, other) {
            ((a, Some(x)), (b, Some(y))) if a == b => self.choice_before(x, y),
            ((a, _), (b, _)) => a < b,
        }
    }

    /// The frame of `task` the barrier answers first: the least by its
    /// stage, the innermost of two alike (`staged`).
    pub(crate) fn staged(&self, task: &Task) -> Option<Until> {
        task.stack
            .iter()
            .rev()
            .filter_map(|frame| match frame {
                Frame::KnownBy { until, .. } => Some(*until),
                _ => None,
            })
            .reduce(|least, until| {
                if self.named_before(self.until_stage(until), self.until_stage(least)) {
                    until
                } else {
                    least
                }
            })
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
                && self.reading.compare_choices(one, other) == std::cmp::Ordering::Less)
    }

    /// What `task`, inside `at`, waits to read at a barrier, with the group
    /// that answers it (`reads_whole`).
    pub(crate) fn reads_whole(&self, at: At, task: &Task) -> Option<(At, Target)> {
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
            Program::Verb(Verb::Head(hole)) => {
                let value = self.reading.hole_value(hole);
                let summary =
                    self.store(task.group.block)
                        .summary(&self.reading, task.group.group, value);
                // A decided hole's head waits for its decision, which no
                // barrier reads in its place (`head_read`).
                let decided = || {
                    self.reading
                        .head_read(hole, |decided| {
                            self.store(task.group.block)
                                .decision_of(task.group.group, decided.hole())
                        })
                        .is_some()
                };
                (summary.values > 0 && summary.heads[0].is_none() && decided())
                    .then(|| answering(Target::Hole(hole)))
                    .flatten()
            }
            _ => None,
        }
    }

    /// What the innermost group of `at`'s chain that froze `target` froze
    /// it at, with that group (`frozen_at`).
    pub(crate) fn frozen_at(&self, at: At, target: Target) -> Option<(At, ValueId)> {
        self.chain(at)
            .into_iter()
            .find_map(|y| self.work(y).frozen.get(target).map(|value| (y, value)))
    }

    /// What `at` holds of `target` to freeze it at (`frozen_now`): a hole
    /// what the innermost freeze of it on the chain read, else its settled
    /// value.
    pub(crate) fn frozen_now(&self, at: At, target: Target) -> Option<ValueId> {
        match target {
            Target::Hole(hole) => {
                self.frozen_at(at, target)
                    .map(|(_, value)| value)
                    .or_else(|| {
                        self.store(at.block)
                            .settled_value(&self.reading, at.group, hole)
                    })
            }
            Target::Fact(fact) => self
                .held(at, fact)
                .or_else(|| self.reading.rules.least(fact.kind())),
        }
    }

    /// `at` freezes `target` at what it holds (`freeze`): every read of it
    /// inside `at` reads that from now on (`frozen_read`), so each reader
    /// waiting on it is woken to read it.
    fn freeze(&mut self, at: At, target: Target) {
        let Some(value) = self.frozen_now(at, target) else {
            return;
        };
        if self.work(at).frozen.get(target).is_some() {
            return;
        }
        self.work_mut(at).frozen.insert(target, value);
        for id in self.task_ids() {
            let task = self.task(id);
            if self.within(task.group, at)
                && crate::tasks::barrier_target(task.program) == Some(target)
            {
                self.wake_task(id);
            }
        }
    }

    /// Two runs at one place, by their actions, then by their names
    /// (`run_before`): two runs of one action, each in a group of one
    /// chain, are in one order whatever the order of the tasks.
    fn run_before(&self, one: &Task, other: &Task) -> bool {
        let (p, q) = (self.run_place(one), self.run_place(other));
        let action = |task: &Task| match task.origin {
            Origin::Performing(action) => Some(action),
            _ => None,
        };
        let action_before =
            |x: Posed, y: Posed| self.reading.compare_choices(x, y) == std::cmp::Ordering::Less;
        let named_before = || self.name_order(&one.name, &other.name) == std::cmp::Ordering::Less;
        placed_lt(p, q)
            || (placed_eq(p, q)
                && match (action(one), action(other)) {
                    (Some(x), Some(y)) => {
                        action_before(x, y) || (!action_before(y, x) && named_before())
                    }
                    (Some(_), None) => true,
                    (None, Some(_)) => false,
                    (None, None) => named_before(),
                })
    }

    /// The groups a stuck `at` refuses: those inside it with nothing open
    /// inside, a trial counted whole; or `at` itself (`stuck_inside`).
    fn stuck_inside(&self, at: At, waiting: &[u32]) -> Vec<At> {
        if self.through(at) {
            return vec![at];
        }
        let holds_choice = |h: At| {
            waiting
                .iter()
                .any(|id| self.within(self.task(*id).group, h))
        };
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
                let leaf = self.through(*h)
                    || (!inner.iter().any(|x| self.strictly(*x, *h)) && !holds_choice(*h));
                leaf && !hidden
            })
            .collect();
        if found.is_empty() && !holds_choice(at) {
            vec![at]
        } else {
            found
        }
    }

    /// Every stuck group at the least place, refused at once
    /// (`refuse_stuck`).
    fn refuse_stuck(&mut self, groups: Vec<At>, waiting: Vec<u32>) {
        let opened = |at: At| self.work(at).opened_at;
        let placed = |id: u32| {
            crate::tasks::choice_run(self.task(id)).and_then(|action| self.place_of(action))
        };
        let places: Vec<Option<Place>> = groups
            .iter()
            .map(|at| opened(*at))
            .chain(waiting.iter().map(|id| placed(*id)))
            .collect();
        let Some(place) = places.into_iter().reduce(|least, place| {
            if placed_lt(place, least) {
                place
            } else {
                least
            }
        }) else {
            return;
        };
        // a waiting choice is given up as its trial would be: nothing it
        // wrote, nothing to give back
        let given_up: Vec<u32> = waiting
            .into_iter()
            .filter(|id| placed_eq(placed(*id), place))
            .collect();
        for id in given_up {
            self.end_task(id);
        }
        let opened = |at: At| self.work(at).opened_at;
        let at_least: Vec<At> = groups
            .into_iter()
            .filter(|at| placed_eq(opened(*at), place))
            .collect();
        for at in at_least {
            if !self.exists(at) {
                continue;
            }
            if self.store(at.block).explained(at.group) {
                for cause in self.causes_of(at) {
                    self.state.blocks[at.block as usize]
                        .store
                        .met_conflict(at.group, cause.met, cause.from, None);
                }
                let waited = self.waited(at);
                let place = self.work(at).opened_at;
                let store = &mut self.state.blocks[at.block as usize].store;
                let after = store.after_conflicts(at.group);
                let from = store.kept(Source::Run(place), after);
                store.met_conflict(at.group, Met::Stuck(waited), from, None);
            }
            self.ended(at, Err(taken_back()));
        }
    }

    /// The causes of the trials given up around `at` for a hole a task
    /// inside `at` waits on, through its class (`causes_of`): the stuck
    /// group rests on them, and they join the explanation as conflicts of
    /// its block's work.
    fn causes_of(&self, at: At) -> Vec<ConflictOf<Words<'w, W, R>>> {
        let waited: Vec<luminus_rules::Hole> = self
            .waited(at)
            .into_iter()
            .filter_map(|target| match target {
                Waited::Hole(hole) => Some(hole),
                Waited::Fact(_) => None,
            })
            .collect();
        let store = self.store(at.block);
        let mut causes = Vec::new();
        for y in store.group(at.group).chain.iter() {
            for (hole, cause) in &store.layer(*y).trials_given_up {
                let value = self.reading.hole_value(*hole);
                if waited
                    .iter()
                    .any(|other| store.same_class(at.group, value, self.reading.hole_value(*other)))
                {
                    causes.push(cause.clone());
                }
            }
        }
        causes
    }

    /// A choice's trial that failed hands the causes it keeps to the
    /// attempt around it, before it ends (`handed_up`).
    fn handed_up(&mut self, at: At) {
        let store = &mut self.state.blocks[at.block as usize].store;
        if store.group(at.group).for_hole.is_none() {
            return;
        }
        let Some(up) = store.group(at.group).up else {
            return;
        };
        let around = store.attempt_of(up);
        let given_up = std::mem::take(&mut store.layer_mut(at.group).trials_given_up);
        store.layer_mut(around).trials_given_up.extend(given_up);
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
    /// (`barrier_step`), the tasks inside it `inside`: the reads no choice
    /// can move; the least of a choice and a frame, by the stage each
    /// names; a fact read whole; the stuck groups.
    pub(crate) fn barrier_step(&self, at: At, inside: &[u32]) -> Option<BarrierStep> {
        // first every read no choice can move: of a hole whose class holds
        // a value, which a value told after meets by the equation
        let reads: Vec<(At, Target)> = inside
            .iter()
            .filter_map(|id| self.reads_whole(at, self.task(*id)))
            .collect();
        let of_values: Vec<(At, Target)> = reads
            .iter()
            .copied()
            .filter(|(_, target)| matches!(target, Target::Hole(_)))
            .collect();
        if !of_values.is_empty() {
            return Some(BarrierStep::Freeze(of_values));
        }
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
        let ready = inside
            .iter()
            .copied()
            .filter(|id| self.ready_choice(self.task(*id)))
            .filter_map(|id| crate::tasks::choice_run(self.task(id)).map(|action| (id, action)))
            .reduce(|least, choice| {
                let before = self.choice_before(choice.1, least.1)
                    || (!self.choice_before(least.1, choice.1)
                        && self.run_before(self.task(choice.0), self.task(least.0)));
                if before { choice } else { least }
            });
        // the least frame, answered "not known" once no choice before its
        // stage is left
        let open_read = inside
            .iter()
            .copied()
            .filter_map(|id| self.staged(self.task(id)).map(|until| (id, until)))
            .reduce(|least, read| {
                let (one, other) = (self.until_stage(read.1), self.until_stage(least.1));
                let before = self.named_before(one, other)
                    || (!self.named_before(other, one)
                        && self.run_before(self.task(read.0), self.task(least.0)));
                if before { read } else { least }
            });
        let choice = match (least, ready) {
            (Some((group, action)), Some((id, ready))) => {
                Some(if self.choice_before(ready, action) {
                    (ready, BarrierStep::Open(id))
                } else {
                    (action, BarrierStep::Start(group, action))
                })
            }
            (Some((group, action)), None) => Some((action, BarrierStep::Start(group, action))),
            (None, Some((id, ready))) => Some((ready, BarrierStep::Open(id))),
            (None, None) => None,
        };
        match (choice, open_read) {
            (Some((action, _)), Some((id, until)))
                if self.named_before(
                    self.until_stage(until),
                    (self.stage_of(action), Some(action)),
                ) =>
            {
                return Some(BarrierStep::NotKnown(id, until));
            }
            (Some((_, step)), _) => return Some(step),
            (None, Some((id, until))) => return Some(BarrierStep::NotKnown(id, until)),
            (None, None) => {}
        }
        // then the reads every choice could still move: a fact read whole
        if !reads.is_empty() {
            return Some(BarrierStep::Freeze(reads));
        }
        let waiting: Vec<u32> = inside
            .iter()
            .copied()
            .filter(|id| crate::tasks::choice_run(self.task(*id)).is_some())
            .collect();
        Some(BarrierStep::Refuse(
            self.stuck_inside(at, &waiting),
            waiting,
        ))
    }

    /// `decision` of `at` taken.
    pub(crate) fn decide_group(&mut self, at: At, decision: Decision) {
        match decision {
            Decision::Own(step) => match step {
                OwnStep::Candidate(id, action) => self.open_candidate(id, action),
                OwnStep::End(answer) => {
                    if self.store(at.block).group(at.group).failed {
                        self.handed_up(at);
                    }
                    self.ended(at, answer);
                }
                OwnStep::Leave(id, answer) => self.back_to(id, answer),
                OwnStep::Keep(value) => self.keep(at, value),
                OwnStep::Unanswered(refused, action) => {
                    let up = self.up(at).expect("a trial is inside a group");
                    self.ended(at, Err(refused));
                    let place = self.place_of(action);
                    let from = self.state.blocks[up.block as usize]
                        .store
                        .kept(Source::Run(place), Sources::NONE);
                    self.met_conflict(up, Met::Unanswered { action, refused }, from, None);
                }
                OwnStep::Again(question, joined) => self.again(at, question, joined),
            },
            Decision::Barrier(step) => {
                self.counts.barriers += 1;
                match step {
                    BarrierStep::Open(id) => self.open_trial(id),
                    BarrierStep::Start(group, action) => self.start_choice(group, action),
                    BarrierStep::Freeze(frozen) => {
                        for (group, target) in frozen {
                            if self.exists(group) {
                                self.freeze(group, target);
                            }
                        }
                    }
                    BarrierStep::NotKnown(id, until) => {
                        let group = self.task(id).group;
                        self.read_after_conflicts(id, group);
                        self.cut(id, until);
                        self.wake_task(id);
                    }
                    BarrierStep::Refuse(groups, waiting) => self.refuse_stuck(groups, waiting),
                }
            }
        }
    }
}
