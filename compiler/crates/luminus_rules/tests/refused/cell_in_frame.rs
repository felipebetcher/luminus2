//! A cell kept in a frame across an `.await`: the copies of a paused run
//! would see each other's changes through it.
//! refused: changes behind a shared reference: it cannot be shared by rules, nor frozen by a run
//! refused: required by a bound in `luminus_rules::begin`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Datum, Question, ask, waits};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Tenfold(u32);
impl Question for Tenfold {
    type Answer = u32;
}

#[waits]
fn counts<'w>(counter: &'w std::cell::Cell<u32>) -> u32 {
    let asked = ask(Tenfold(1)).await.unwrap_or(0);
    counter.set(counter.get() + asked);
    counter.get()
}

fn main() {
    let _ = counts;
}
