//! The engine: it runs any listing of `luminus_rules`, and knows no
//! feature. It is `scratchpad/proof/Engine.v` in Rust, definition by
//! definition; `scratchpad/kernel-on-machine/engine.md` is its design and
//! `scratchpad/kernel-on-machine/boundary.md` the line between it and the
//! rules.
//!
//! This file is the engine's face: what the crates over the engine call
//! to run a language. The engine reads a language only through
//! `luminus_rules::engine`.

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the steps 4 to 7 of RUST.md run the store")
)]
mod classes;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the steps 4 to 7 of RUST.md run the store")
)]
mod language;
#[cfg(test)]
mod model_states;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the steps 4 to 7 of RUST.md run the store")
)]
mod store;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the steps 4 to 7 of RUST.md run the store")
)]
mod tell;

use std::marker::PhantomData;

use luminus_rules::engine::{Owned, Posed, Rules};
use luminus_rules::{Erased, Question, Refusal, Runs};

/// The steps of `scratchpad/kernel-on-machine/RUST.md` that fill a body.
const INSIDE: &str = "the engine's inside (RUST.md, steps 2 to 7)";

/// A run of a language over the world `W`.
pub struct Machine<'w, W: Runs + 'w, R: Rules<'w, W>> {
    rules: R,
    world: &'w W,
    blocks: PhantomData<Posed>,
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    /// A value frozen at a barrier moved: a fact read whole, or a hole by
    /// its description.
    FedBack(Frozen),
    /// A class read by head holds two heads the language took as one: the
    /// hole, and the two least heads, each with its number of parts.
    TwoHeads {
        hole: Erased,
        heads: [(Erased, u32); 2],
    },
    /// A conflict at a hole that two makers side by side each made and
    /// told.
    OneHoleTwoUnknowns(Erased),
    /// A value whose parts do not lie below it by the language's measure.
    Unmeasured(Erased),
    /// Two distinct choices the order by structure finds equal.
    Alike(Posed, Posed),
}

/// What was frozen and moved.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// Each block's question asked once, in a group of its own, with the
    /// rules run in `world` (`Engine.v`, the start).
    pub fn conduct(rules: R, world: &'w W, blocks: &[Posed]) -> Self {
        let _ = (rules, world, blocks);
        unimplemented!("{INSIDE}")
    }

    /// Takes steps until none is left, or `limit` steps were taken. A
    /// limit only refuses: nothing is answered for a run it stops.
    pub fn run(&mut self, limit: u64) -> Ending {
        let _ = (&self.rules, self.world, limit);
        unimplemented!("{INSIDE}")
    }

    /// The steps taken in an order drawn from `seed`: every order ends
    /// alike, so it changes no answer.
    pub fn draw_order(&mut self, seed: u64) {
        let _ = seed;
        unimplemented!("{INSIDE}")
    }

    /// The verdict of the block asked as `block`, where it has left. A
    /// block the explanation refused is refused with what the world says
    /// of its error (`Runs::fault`).
    pub fn verdict<Q: Question>(&self, block: Q) -> Option<Result<Q::Answer, Refusal>> {
        let _ = block;
        unimplemented!("{INSIDE}")
    }

    /// What the world said of each root of the block asked as `block`,
    /// where the explanation refused it (`Runs::fault`): one refusal for
    /// each root, the roots by the least place of their sources, then by
    /// the order by structure, so the list is a function of the roots.
    /// Empty for a block that answered, or one its own rule refused.
    pub fn errors<Q: Question>(&self, block: Q) -> Vec<Refusal> {
        let _ = block;
        unimplemented!("{INSIDE}")
    }

    /// The fault of the rules the run ended at.
    pub fn fault(&self) -> Option<Fault> {
        unimplemented!("{INSIDE}")
    }

    /// Each fact Root holds, with its value, read as what the fact holds.
    pub fn facts(&self) -> Vec<(Owned, Erased)> {
        unimplemented!("{INSIDE}")
    }

    /// What the run did, counted.
    pub fn counts(&self) -> Counts {
        unimplemented!("{INSIDE}")
    }

    /// The steps taken.
    pub fn steps_taken(&self) -> u64 {
        unimplemented!("{INSIDE}")
    }
}
