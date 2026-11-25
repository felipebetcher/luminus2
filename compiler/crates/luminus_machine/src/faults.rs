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
//! Time: each freeze of a group, a settled value or a fact's view; each
//! read of a head, kept in a layer or waited on by a task, one find; a
//! class found with two heads, two finds for each equation's run of its
//! block.

use luminus_rules::engine::{Rules, ValueId, Verb};
use luminus_rules::{Hole, Runs};

use crate::engine::{At, Engine, Name, Target};
use crate::language::Language;
use crate::tasks::{Program, equation_run};
use crate::{Fault, Frozen};

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// The fault of the rules the state holds, of several the least by
    /// structure (`fault_now`).
    pub(crate) fn fault_now(&self) -> Option<Fault> {
        self.fed_back().or_else(|| self.two_heads())
    }

    /// A value a group froze that moved, the least by the group's name
    /// and then by the order of targets (`FedBack`).
    fn fed_back(&self) -> Option<Fault> {
        let mut least: Option<(&Name, Target)> = None;
        for (block, held) in self.state.blocks.iter().enumerate() {
            for (index, work) in held.work.iter().enumerate() {
                let Some(work) = work else { continue };
                let at = At {
                    block: u32::try_from(block).expect("fewer than 2^32 blocks"),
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

    /// Targets in an order by structure: holes first, by their values;
    /// then facts, which no order by structure the listing gives orders,
    /// so of two the first stays (`target_before`).
    pub(crate) fn target_before(&self, one: Target, other: Target) -> bool {
        match (one, other) {
            (Target::Hole(x), Target::Hole(y)) => {
                self.reading
                    .compare_values(self.reading.hole_value(x), self.reading.hole_value(y))
                    == std::cmp::Ordering::Less
            }
            (Target::Hole(_), Target::Fact(_)) => true,
            (Target::Fact(_), _) => false,
        }
    }

    /// A class read by head that holds two heads the language took as
    /// one, where none of its equations still runs: the least hole, then
    /// the earliest group, with the class's two least heads (`TwoHeads`).
    fn two_heads(&self) -> Option<Fault> {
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
        for at in self.groups() {
            for hole in self.store(at.block).layer(at.group).heads_read.iter() {
                consider(self, at, *hole);
            }
        }
        for task in self.state.tasks.iter().flatten() {
            if let Program::Verb(Verb::Head(hole)) = task.program {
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
