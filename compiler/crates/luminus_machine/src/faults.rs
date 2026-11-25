//! The faults of the rules a state holds (`Engine.v`, `fault_now`): a
//! value frozen at a barrier that moved (`FedBack`), and a class read by
//! head that holds two heads (`TwoHeads`). Of several, the least by
//! structure is named, so that which was told first is nowhere in it.
//!
//! A fault reads nothing in a failed group, and nothing that met a
//! conflict: running, a conflict fails its group; explaining, it is kept
//! on the class or fact it met, which takes in what is told of it after
//! (`conflicting_in`).
//!
//! **What is read.** The state before a step held no fault, so a fault
//! is one the step made, and is read only where the step changed
//! something (`Suspects`). A frozen value moves only where its block's
//! store changed: the freezes of those blocks are read. A class read by
//! head comes to hold two heads, or to be read so with no equation's run
//! still settling it, only where it merged, where an equation's run on it
//! ended, or where a task came to read it: the reads of a head kept in
//! the layers of the groups whose view holds a class the step merged or
//! settled, the tasks waiting on such a class, and the tasks that may
//! step are read.
//!
//! The debug net reads every freeze and every read of a head, and checks
//! that the suspects found the same fault.
//!
//! Time: for each block whose store a step changed, its freezes, a
//! settled value or a fact's view each; for each class the step merged or
//! settled, in the group that changed it and each group inside, its
//! members, a lookup of each hole among the reads of a head, and the
//! tasks waiting on it; each task that may step; a class found with two
//! heads, two finds for each equation's run of its block.

use luminus_rules::engine::{Rules, ValueId, Verb};
use luminus_rules::{Hole, Runs};

use crate::engine::{At, Engine, Key, Name, Suspects, Target};
use crate::language::Language;
use crate::tasks::{Program, equation_run};
use crate::{Fault, Frozen};

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// The fault of the rules the state holds, of several the least by
    /// structure (`fault_now`).
    pub(crate) fn fault_now(&self) -> Option<Fault> {
        let found = self.faults_in(&self.state.suspects);
        debug_assert_eq!(
            found,
            self.faults_in(&self.everything()),
            "a fault a step made where it marked nothing (`Suspects`)"
        );
        found
    }

    /// The fault of the rules among `suspects`, of several the least.
    fn faults_in(&self, suspects: &Suspects) -> Option<Fault> {
        self.fed_back(suspects).or_else(|| self.two_heads(suspects))
    }

    /// Everything a fault may read, for the debug net: every block, every
    /// read of a head kept in a layer and every task that reads one.
    fn everything(&self) -> Suspects {
        let mut all = Suspects::default();
        for at in self.groups() {
            all.block(at.block);
            for hole in self.store(at.block).layer(at.group).heads_read.iter() {
                all.class(at, self.reading.hole_value(*hole));
            }
        }
        for task in self.state.tasks.iter().flatten() {
            if let Program::Verb(Verb::Head(hole)) = task.program {
                all.class(task.group, self.reading.hole_value(hole));
            }
        }
        all
    }

    /// A value a group froze that moved, the least by the group's name
    /// and then by the order of targets (`FedBack`).
    fn fed_back(&self, suspects: &Suspects) -> Option<Fault> {
        let mut least: Option<(&Name, Target)> = None;
        for block in &suspects.blocks {
            let held = &self.state.blocks[*block as usize];
            for (index, work) in held.work.iter().enumerate() {
                let Some(work) = work else { continue };
                let at = At {
                    block: *block,
                    group: crate::store::GroupIndex(
                        u32::try_from(index).expect("fewer than 2^32 groups"),
                    ),
                };
                for (target, value) in &work.frozen {
                    if self.conflicting_in(at, *target)
                        || self.frozen_now(at, *target) == Some(*value)
                    {
                        continue;
                    }
                    let earlier = least.is_none_or(|(name, other)| {
                        work.gid < *name
                            || (work.gid == *name && self.target_before(*target, other))
                    });
                    if earlier {
                        least = Some((&work.gid, *target));
                    }
                }
            }
        }
        least.map(|(_, target)| {
            Fault::FedBack(match target {
                Target::Fact(fact) => Frozen::Fact(fact),
                Target::Hole(hole) => Frozen::Hole(self.reading.holes.description(hole)),
            })
        })
    }

    /// Targets in an order by structure (`target_before`): holes first, by
    /// their values; then facts, by the blocks that own them, in the order
    /// they were asked, then by the listing's order of facts.
    pub(crate) fn target_before(&self, one: Target, other: Target) -> bool {
        match (one, other) {
            (Target::Hole(x), Target::Hole(y)) => {
                self.reading
                    .compare_values(self.reading.hole_value(x), self.reading.hole_value(y))
                    == std::cmp::Ordering::Less
            }
            (Target::Hole(_), Target::Fact(_)) => true,
            (Target::Fact(one), Target::Fact(other)) => self
                .owner(one)
                .cmp(&self.owner(other))
                .then_with(|| self.reading.compare_facts(one, other))
                .is_lt(),
            (Target::Fact(_), Target::Hole(_)) => false,
        }
    }

    /// A class read by head that holds two heads the language took as
    /// one, where none of its equations still runs: the least hole, then
    /// the earliest group, with the class's two least heads (`TwoHeads`).
    fn two_heads(&self, suspects: &Suspects) -> Option<Fault> {
        let mut least: Option<(Hole, At)> = None;
        let mut consider = |engine: &Self, at: At, hole: Hole| {
            if engine.failed_at(at) || engine.conflicting_in(at, Target::Hole(hole)) {
                return;
            }
            let store = engine.store(at.block);
            let value = engine.reading.hole_value(hole);
            if store.summary(&engine.reading, at.group, value).heads[1].is_none()
                || engine.settling(at, value)
            {
                return;
            }
            let earlier = least.is_none_or(|(other, other_at)| {
                match engine
                    .reading
                    .compare_values(value, engine.reading.hole_value(other))
                {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Equal => engine.work(at).gid < engine.work(other_at).gid,
                    std::cmp::Ordering::Greater => false,
                }
            });
            if earlier {
                least = Some((hole, at));
            }
        };
        let mut parts = Vec::new();
        for (changed, value) in &suspects.classes {
            if !self.exists(*changed) {
                continue;
            }
            let store = self.store(changed.block);
            for group in store.subtree(changed.group) {
                let at = At {
                    block: changed.block,
                    group,
                };
                let heads_read = &store.layer(group).heads_read;
                for member in store.class_members(group, *value) {
                    if let crate::language::Shape::Hole(hole) =
                        self.reading.shape(member, &mut parts)
                        && heads_read.contains(&hole)
                    {
                        consider(self, at, hole);
                    }
                }
                let key = Key::Class(changed.block, store.class_root(group, *value));
                for id in self.state.waits.get(&key).into_iter().flatten() {
                    if let Some(task) = &self.state.tasks[*id as usize]
                        && let Program::Verb(Verb::Head(hole)) = task.program
                    {
                        consider(self, task.group, hole);
                    }
                }
            }
        }
        for id in &self.state.ready {
            if let Some(task) = &self.state.tasks[*id as usize]
                && let Program::Verb(Verb::Head(hole)) = task.program
            {
                consider(self, task.group, hole);
            }
        }
        let (hole, at) = least?;
        let heads = self
            .store(at.block)
            .summary(&self.reading, at.group, self.reading.hole_value(hole))
            .heads
            .map(|head| {
                let (head, parts) = head.expect("a class with two heads");
                (
                    self.reading
                        .value(self.reading.imitation(hole, head, parts)),
                    parts,
                )
            });
        Some(Fault::TwoHeads {
            hole: self.reading.holes.description(hole),
            heads,
        })
    }

    /// Whether an equation's run that does not stand in a failed group
    /// still runs on a member of `value`'s class in `at`'s view, which
    /// may yet refuse (`settling`).
    fn settling(&self, at: At, value: ValueId) -> bool {
        let store = self.store(at.block);
        self.state.tasks.iter().flatten().any(|task| {
            task.group.block == at.block
                && !self.failed_at(task.group)
                && equation_run(&task.stack).is_some_and(|(one, other)| {
                    store.same_class(at.group, one, value)
                        || store.same_class(at.group, other, value)
                })
        })
    }
}
