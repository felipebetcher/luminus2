//! The faults of the rules a state holds (`Engine.v`, `fault_now`): a
//! value frozen at a barrier that moved (`FedBack`). Of several, the least
//! by structure is named, so that which was told first is nowhere in it.
//! A hole frozen is what every read at a barrier after it reads
//! (`frozen_now`), so it never moves: only the facts are read.
//!
//! A fault reads nothing in a failed group, and nothing that met a
//! conflict: running, a conflict fails its group; explaining, it is kept
//! on the class or fact it met, which takes in what is told of it after
//! (`conflicting_in`).
//!
//! **What is read.** The state before a step held no fault, so a fault
//! is one the step made, and is read only where the step changed
//! something (`Suspects`). A frozen value moves only where its block's
//! store changed: the freezes of those blocks are read.
//!
//! The checks of the state read every freeze, and check that the suspects
//! found the same fault (`checks.rs`).
//!
//! Time: for each block whose store a step changed, its freezes of
//! facts, a fact's view each.

use luminus_rules::Runs;
use luminus_rules::engine::{Owned, Rules};

use crate::Fault;
use crate::engine::{At, Engine, Name, Suspects, Target};
use crate::language::Language;

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// The fault of the rules the state holds, of several the least by
    /// structure (`fault_now`).
    pub(crate) fn fault_now(&self) -> Option<Fault> {
        self.faults_in(&self.state.suspects)
    }

    /// The fault of the rules among `suspects`, of several the least.
    pub(crate) fn faults_in(&self, suspects: &Suspects) -> Option<Fault> {
        self.fed_back(suspects)
    }

    /// A fact a group froze that moved, the least by the group's name
    /// and then by the order of facts (`FedBack`).
    fn fed_back(&self, suspects: &Suspects) -> Option<Fault> {
        let mut least: Option<(&Name, Owned)> = None;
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
                    let Target::Fact(fact) = *target else {
                        continue;
                    };
                    if self.conflicting_in(at, *target)
                        || self.frozen_now(at, *target) == Some(*value)
                    {
                        continue;
                    }
                    let earlier = least.is_none_or(|(name, other)| {
                        let order = self.name_order(&work.gid, name);
                        order.is_lt()
                            || (order.is_eq() && self.target_before(*target, Target::Fact(other)))
                    });
                    if earlier {
                        least = Some((&work.gid, fact));
                    }
                }
            }
        }
        least.map(|(_, fact)| Fault::FedBack(fact))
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
}
