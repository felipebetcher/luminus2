//! The engine: it runs any listing of `luminus_rules`, and knows no
//! feature. It is `scratchpad/proof/Engine.v` in Rust, definition by
//! definition; `scratchpad/kernel-on-machine/engine.md` is its design and
//! `scratchpad/kernel-on-machine/boundary.md` the line between it and the
//! rules.
//!
//! This file is the engine's face: what the crates over the engine call
//! to run a language. The engine reads a language only through
//! `luminus_rules::engine`.

#![feature(coroutine_trait)]

mod classes;
mod engine;
mod explanation;
mod faults;
mod groups;
mod language;
#[cfg(test)]
mod model_states;
mod orders;
mod reading;
mod stability;
mod store;
mod tasks;
mod tell;
mod trace;

use std::any::TypeId;

use luminus_rules::engine::{Answer, Owned, Posed, Rules};
use luminus_rules::{Erased, Question, Refusal, Runs};

use crate::engine::Engine;

/// The prototype of one order (`scratchpad/kernel-on-machine/one-order.md`),
/// for the measure alone: a read of a hole whose class holds a value and no
/// head answers that value at once; an order drawn is the queue taken
/// first in, first out, a decision only where no task can step.
pub(crate) fn one_order() -> bool {
    one_order_level() > 0
}

/// 2 adds: two values of one class meet by the language's equation alone,
/// never taken apart, and a read of a hole answers the least value of its
/// class that has a head, else the least value, never an imitation.
pub(crate) fn one_order_level() -> u8 {
    static LEVEL: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *LEVEL.get_or_init(|| {
        std::env::var("LUMINUS_ONE_ORDER")
            .ok()
            .and_then(|level| level.parse().ok())
            .unwrap_or(0)
    })
}

/// For the measure of the barrier alternative alone: the steps a run
/// reports are its rounds times a million plus its barriers.
pub(crate) fn steps_are_rounds() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LUMINUS_STEPS_ARE_ROUNDS").is_some())
}
/// The barrier prototype's variant, for the measure alone
/// (`LUMINUS_BARRIER`): which of its changes a run takes, by name, apart
/// by commas: `promised` (a read at a barrier waits while its class holds
/// a decided hole not decided yet), `pin` (a hole read by head at a
/// barrier is not watched for `FedBack`), `unsettled` (a read by head is
/// answered at a barrier whatever equation runs on its class); `scopes`
/// is read by the checker (`same_solutions`).
pub(crate) fn barrier_takes(change: &str) -> bool {
    static TAKEN: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();
    TAKEN
        .get_or_init(|| {
            std::env::var("LUMINUS_BARRIER")
                .unwrap_or_default()
                .split(',')
                .filter(|taken| !taken.is_empty())
                .map(str::to_owned)
                .collect()
        })
        .iter()
        .any(|taken| taken == change)
}

pub use crate::orders::Reached;
use crate::reading::Reading;

/// A run of a language over the world `W`.
pub struct Machine<'w, W: Runs + 'w, R: Rules<'w, W>> {
    engine: Engine<'w, W, R>,
    /// What the run did before it was explained, where it was.
    ran: Option<Counts>,
}

/// How a run ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ending {
    /// No step is left.
    Done,
    /// The limit of steps was reached: nothing is answered for it.
    Stopped,
    /// The run ended at a fault of the rules (`Machine::fault`).
    Faulted,
}

/// A fault of the rules: it ends the run, in no order a rule can catch.
/// Of several a state holds, the least by structure is named
/// (`Engine.v`, `fault_now`). A hole is named by what its maker said.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Fault {
    /// A value frozen at a barrier moved: a fact read whole, or a hole by
    /// its description.
    FedBack(Frozen),
    /// A conflict at a hole that two makers side by side each made and
    /// told.
    OneHoleTwoUnknowns(Erased),
    /// A value whose parts do not lie below it by the language's measure.
    Unmeasured(Erased),
    /// Two distinct choices the order by structure finds equal.
    Alike(Posed, Posed),
}

/// What was frozen and moved.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Frozen {
    Fact(Owned),
    Hole(Erased),
}

/// What a run did, counted where it is done: what the measures write. No
/// step reads it.
#[derive(Clone, Copy, Default, Debug)]
pub struct Counts {
    /// Questions asked whose rule ran.
    pub rules_run: u64,
    /// Questions asked that ran their rule in a round.
    pub rounds: u64,
    /// Rounds started again from what the last one answered.
    pub rounds_again: u64,
    /// Questions asked and answered at once, by a question open above.
    pub answered_at_once: u64,
    /// Two classes met through their canonical members.
    pub meetings: u64,
    /// Runs of the language's equation.
    pub equation_tasks: u64,
    /// Holes made as parts of an imitation.
    pub part_holes: u64,
    /// Decisions taken at a barrier.
    pub barriers: u64,
    /// What barriers read (the barrier prototype's `trace.rs`): each task
    /// and group a census or a freeze walks.
    pub barrier_reads: u64,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// Each block's question asked once, in a group of its own, with the
    /// rules run in `world` (`Engine.v`, the start). Any question may be a
    /// block's: its rule runs in the block's group, and the facts named by
    /// the block's datum are the block's.
    pub fn conduct(rules: R, world: &'w W, blocks: &[Posed]) -> Self {
        Machine {
            engine: Engine::start(rules, world, blocks),
            ran: None,
        }
    }

    /// Takes steps until none is left, or `limit` steps were taken. A
    /// limit only refuses: nothing is answered for a run it stops.
    ///
    /// Where the engine refused a block, the run is asked again,
    /// explaining (`engine.md`, section 10): in one order, keeping the
    /// conflicts of each block's own work. Each refused block's roots are
    /// said by the world (`Runs::fault`), and the block is refused with
    /// the least. The verdicts and Root's facts are the run's: a block
    /// refused running is refused explaining.
    pub fn run(&mut self, limit: u64) -> Ending {
        let ended = self.steps_until(limit);
        self.say_counts("run", ended);
        if ended != Ending::Done || self.engine.explaining || !self.engine.any_taken_back() {
            return ended;
        }
        self.ran = Some(self.counts());
        let verdicts: Vec<Option<Answer>> = self
            .engine
            .state
            .blocks
            .iter()
            .map(|block| block.verdict)
            .collect();
        self.engine.explain();
        let explained = self.steps_until(limit);
        self.say_counts("explained", explained);
        if explained != Ending::Done {
            return explained;
        }
        self.engine.report_roots();
        for (block, verdict) in self.engine.state.blocks.iter_mut().zip(verdicts) {
            block.verdict = match (verdict, block.errors.first()) {
                (Some(Err(_)), Some(error)) => Some(Err(*error)),
                _ => verdict,
            };
        }
        Ending::Done
    }

    /// The barrier prototype's counts of a run, where its trace is asked.
    fn say_counts(&self, what: &str, ended: Ending) {
        if crate::trace::asked() {
            eprintln!(
                "barrier-count {what} {ended:?} drawn={} steps={} barriers={} reads={}",
                self.engine.drawn.is_some(),
                self.engine.steps,
                self.engine.counts.barriers,
                self.engine.trace.reads.get()
            );
        }
    }

    fn steps_until(&mut self, limit: u64) -> Ending {
        while self.engine.steps < limit {
            if !self.engine.step() {
                return match self.engine.state.faulted {
                    Some(_) => Ending::Faulted,
                    None => Ending::Done,
                };
            }
        }
        Ending::Stopped
    }

    /// The steps taken in an order drawn from `seed`: every order ends
    /// alike, so it changes no answer.
    pub fn draw_order(&mut self, seed: u64) {
        self.engine.drawn = Some(seed);
    }

    /// The verdict of the block asked as `block`, where it has left. A
    /// block the explanation refused is refused with what the world says
    /// of its error (`Runs::fault`).
    pub fn verdict<Q: Question>(&self, block: Q) -> Option<Result<Q::Answer, Refusal>> {
        let posed = luminus_rules::posed(block);
        let found = self
            .engine
            .state
            .blocks
            .iter()
            .find(|held| held.posed == posed)?;
        let answer = found.verdict?;
        Some(answer.map(|word| {
            Reading::<W, R>::erased(TypeId::of::<Q::Answer>(), word)
                .read::<Q::Answer>()
                .expect("a block's answer of its question's kind")
        }))
    }

    /// What the world said of each root of the block asked as `block`,
    /// where the explanation refused it (`Runs::fault`): one refusal for
    /// each root, the roots by the least place of their sources, then by
    /// the order by structure, so the list is a function of the roots.
    /// Empty for a block that answered, or one its own rule refused.
    pub fn errors<Q: Question>(&self, block: Q) -> Vec<Refusal> {
        let posed = luminus_rules::posed(block);
        self.engine
            .state
            .blocks
            .iter()
            .find(|held| held.posed == posed)
            .map_or_else(Vec::new, |held| held.errors.clone())
    }

    /// The fault of the rules the run ended at.
    pub fn fault(&self) -> Option<Fault> {
        self.engine.state.faulted
    }

    /// Each fact Root holds, with its value, read as what the fact holds.
    pub fn facts(&self) -> Vec<(Owned, Erased)> {
        self.engine
            .state
            .root
            .iter()
            .map(|(fact, value)| (*fact, self.engine.reading.fact_value(*fact, *value)))
            .collect()
    }

    /// What the run did, counted; of a run explained, what it did before.
    pub fn counts(&self) -> Counts {
        if let Some(ran) = self.ran {
            return ran;
        }
        let mut counts = self.engine.counts;
        counts.barrier_reads = self.engine.trace.reads.get();
        for block in &self.engine.state.blocks {
            let work = block.store.work;
            counts.meetings += work.meetings;
            counts.equation_tasks += work.equation_tasks;
            counts.part_holes += work.part_holes;
        }
        counts
    }

    /// The barrier prototype's counts: decisions at barriers, and what
    /// barriers read (`trace.rs`).
    pub fn barrier_counts(&self) -> (u64, u64) {
        let ran = self.counts();
        (ran.barriers, ran.barrier_reads)
    }

    /// The steps taken.
    pub fn steps_taken(&self) -> u64 {
        if steps_are_rounds() {
            return u64::from(self.engine.max_round) * 1_000_000 + self.engine.counts.barriers;
        }
        self.engine.steps
    }

    /// Every order from the state the run is in, as the model's search
    /// takes them, at most `cap` states, alike states one: what the model
    /// counts over them (`RUST.md`, the reference). The run is left as it
    /// was.
    pub fn every_order(&mut self, cap: u64) -> Reached {
        self.engine.every_order(cap)
    }
}
