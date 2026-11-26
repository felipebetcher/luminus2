//! The checks of the engine's state, where debug assertions are on, as in
//! the one profile the tests build: each block's store keeps what a store
//! keeps (`Store::well_formed`), each view whose cycles a step read finds
//! from what it merged since the one its whole view holds
//! (`Store::cycle_in`), each group's script as the census keeps it is the
//! one its layer's every equation gives (`Store::script_holes`), and the
//! fault the
//! state holds, read from
//! every block, is the one read from the blocks the last step marked
//! (`Suspects`, `faults.rs`). A barrier's decision due a check is taken
//! again on its tasks in the reverse order, on copies, and must leave a
//! state alike (`orders.rs`, `check_barrier_order`): a decision that reads
//! the order of its tasks makes a verdict that reads the order of the run.
//! And a refused run explained must end each block as the run did
//! (`Machine::run`), which costs nothing.
//!
//! **When they run.** A check reads the whole state, so one after every
//! step would cost the square of a block's size. A check runs at the end
//! of a step once the steps since the last check have paid for it: a
//! check that read `n` entries is next due `n / ENTRIES_PER_STEP` steps
//! later, and at the next step where that is none. The state a run ends
//! in is always checked (`Machine::run`).
//!
//! - **What is caught.** A break that lasts is found, at the latest at the
//!   end of the run. A state of fewer than `ENTRIES_PER_STEP` entries is
//!   checked after every step; a state of `n` entries, once in about
//!   `n / ENTRIES_PER_STEP` steps. A break that a later step mends before
//!   the next check goes unseen.
//! - **Where it was made.** A failed check names the steps since the last
//!   check that passed: one of them made the break. With
//!   `LUMINUS_CHECK_EVERY_STEP` set, every step is checked, so the step
//!   that fails is the one that made it. A check changes nothing a run
//!   does, so with the switch the run takes the same steps, and the break
//!   is found at the step that made it.
//!
//! Time: a check, O(n log n) in the entries of the stores' views and the
//! values frozen, for each view whose cycles were read the classes its
//! equations reach, and each layer's equations; a barrier's, two copies of the state and two
//! fingerprints. Over a run, at most `ENTRIES_PER_STEP` entries read per
//! step taken, and one check of the largest state more.

use luminus_rules::Runs;
use luminus_rules::engine::Rules;

use luminus_rules::engine::ValueId;

use crate::engine::{At, Engine, Suspects};
use crate::groups::Decision;

/// The entries a check may read for each step taken, on average over a
/// run. A check reads an entry in about 500 instructions, and the rest of
/// a step takes about 100,000 on `tests/elaboration/`, so the checks cost
/// a few hundredths of a run.
const ENTRIES_PER_STEP: u64 = 8;

/// The steps the check of a pair met as unequal gives the language's
/// equation: one that runs longer says nothing.
const EQUATION_STEPS: u32 = 10_000;

/// How the guard's run of an equation ends, at rest (`check_refused_at_once`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AtRest {
    /// No task it started and no group it opened is left, and nothing
    /// failed or faulted.
    Accepted,
    /// The group it ran in failed.
    Refused,
    /// A task it started waits, a group it opened waits for a barrier's
    /// decision, or the bound of steps was reached.
    Waits,
    /// The copy holds a fault.
    Faulted,
}

/// When the next check is due.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Schedule {
    /// The steps taken when the last check passed.
    passed: u64,
    /// The steps taken by the step the next check follows.
    due: u64,
}

/// Whether every step is checked: `LUMINUS_CHECK_EVERY_STEP` is set.
fn every_step() -> bool {
    static EVERY_STEP: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *EVERY_STEP.get_or_init(|| std::env::var_os("LUMINUS_CHECK_EVERY_STEP").is_some())
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// Where debug assertions are on: two values of two keys, which the
    /// store met in `at` as unequal without the language's equation, are
    /// two the equation refuses (`value_laws`, the law of `unmatched`).
    /// The equation runs on a copy of the state, with all it starts, as
    /// the engine's steps take it: each task it starts (the equations of
    /// the parts it tells, the actions it posts), the own step of each
    /// group it opens (a question asked in a round or under an attempt
    /// ends there), and the end of each step, which finds a cycle. A
    /// barrier's decision is never taken. At rest, it is accepted,
    /// refused, waits or faulted (`AtRest`), read from the copy and never
    /// from a task's absence alone: a task that waits on a group it
    /// opened is in no list of tasks. Where it is accepted, the language
    /// gave one value two keys, a datum its equation reads beside the
    /// parts held in a head, and the check panics there, at the pair, not
    /// at the refusal it would make far from it. Any other end says
    /// nothing, and so does the bound of steps. The state is left as it
    /// was. Cost: one copy of the state and one run of the equation and
    /// what it starts for each pair, met only where a conflict is, and a
    /// census of the block at each step where no task it started can
    /// step.
    pub(crate) fn check_refused_at_once(&mut self, at: At, one: ValueId, other: ValueId) {
        if !cfg!(debug_assertions) || self.explaining {
            return;
        }
        let kept = (self.steps, self.checks, self.counts, self.drawn);
        let merged = std::mem::take(&mut self.merged);
        let copy = self.copy_state();
        let own = std::mem::replace(&mut self.state, copy);
        self.state.blocks[at.block as usize].store.unfail(at.group);
        let tasks_before = self.task_ids();
        let groups_before = self.groups();
        self.equation_task(at, one, other, None);
        let mut rest = AtRest::Waits;
        for _ in 0..EQUATION_STEPS {
            if self.state.faulted.is_some() || self.fault_now().is_some() {
                rest = AtRest::Faulted;
                break;
            }
            if self.failed_at(at) {
                rest = AtRest::Refused;
                break;
            }
            let started: Vec<u32> = self
                .task_ids()
                .into_iter()
                .filter(|id| !tasks_before.contains(id))
                .collect();
            let opened: Vec<At> = self
                .groups()
                .into_iter()
                .filter(|group| !groups_before.contains(group))
                .collect();
            if started.is_empty() && opened.is_empty() {
                rest = AtRest::Accepted;
                break;
            }
            if let Some((id, plan)) = started
                .into_iter()
                .find_map(|id| self.plan(id).map(|plan| (id, plan)))
            {
                self.apply(id, plan);
            } else {
                let own_step = opened.iter().find_map(|group| {
                    self.census(group.block)
                        .deciding()
                        .find(|(at, decision)| at == group && matches!(decision, Decision::Own(_)))
                        .map(|(at, decision)| (at, decision.clone()))
                });
                let Some((group, decision)) = own_step else {
                    break;
                };
                self.decide_group(group, decision);
            }
            for held in &mut self.state.blocks {
                held.store.refused_at_once.clear();
            }
            self.after_tells();
            self.step_ends();
        }
        let done = std::mem::replace(&mut self.state, own);
        self.drop_state(done);
        self.merged = merged;
        (self.steps, self.checks, self.counts, self.drawn) = kept;
        assert!(
            rest != AtRest::Accepted,
            "the language gives two values its equation takes as one two keys: a head holds what the equation reads beside its parts"
        );
    }

    /// Whether a check is due: debug assertions are on, and the steps
    /// since the last check paid for it, or every step is checked.
    pub(crate) fn check_due(&self) -> bool {
        cfg!(debug_assertions) && (self.steps >= self.checks.due || every_step())
    }

    /// The state checked at the end of a step, where a check is due.
    pub(crate) fn check_when_due(&mut self) {
        if self.check_due() {
            self.check();
        }
    }

    /// The state checked, where debug assertions are on. Panics naming the
    /// steps that may have broken it.
    pub(crate) fn check(&mut self) {
        if !cfg!(debug_assertions) {
            return;
        }
        let mut read = 0;
        for block in &self.state.blocks {
            match block.store.well_formed() {
                Ok(entries) => read += entries,
                Err(broken) => panic!("a store left broken by {}: {broken}", self.made_by()),
            }
        }
        for block in 0..self.state.blocks.len() {
            let (reading, store) =
                self.split(u32::try_from(block).expect("fewer than 2^32 blocks"));
            let groups: Vec<_> = store.groups().filter(|g| store.cycles_read(*g)).collect();
            for group in groups {
                let (whole, entries) = store.cycle_in_whole(reading, group);
                assert_eq!(
                    store.cycle_in(reading, group),
                    whole,
                    "a view's cycle read from what it merged is not its whole view's, after {}",
                    self.made_by()
                );
                read += entries;
            }
        }
        for block in 0..self.state.blocks.len() {
            let block = u32::try_from(block).expect("fewer than 2^32 blocks");
            let store = self.store(block);
            for group in store.groups() {
                let at = crate::engine::At { block, group };
                let made = |hole| self.made_inside_hole(at, hole);
                let kept: luminus_structures::Set<_> = store
                    .script_holes(&self.reading, group, made)
                    .into_iter()
                    .collect();
                let whole: luminus_structures::Set<_> = store
                    .script_holes_whole(&self.reading, group, made)
                    .into_iter()
                    .collect();
                assert!(
                    kept == whole,
                    "a group's script as the census keeps it is not its layer's, after {}",
                    self.made_by()
                );
                read += store.layer(group).equations.len() as u64;
            }
        }
        if self.state.faulted.is_none() {
            let mut everything = Suspects::default();
            for (block, held) in (0u32..).zip(&self.state.blocks) {
                everything.block(block);
                read += held
                    .work
                    .iter()
                    .flatten()
                    .map(|work| work.frozen.len() as u64)
                    .sum::<u64>();
            }
            assert_eq!(
                self.faults_in(&self.state.suspects),
                self.faults_in(&everything),
                "a fault made where no step marked (`Suspects`), by {}",
                self.made_by()
            );
        }
        self.checks = Schedule {
            passed: self.steps,
            due: self.steps + (read / ENTRIES_PER_STEP).max(1),
        };
    }

    /// The steps since the last check passed, as a check that fails names
    /// them.
    fn made_by(&self) -> String {
        let first = self.checks.passed + 1;
        if first >= self.steps {
            format!("step {}", self.steps)
        } else {
            format!(
                "one of steps {first} to {} (`LUMINUS_CHECK_EVERY_STEP` names which)",
                self.steps
            )
        }
    }
}
