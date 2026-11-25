//! A `Vec` kept across an `.await`: a frame is `Copy`, and holds no owner.
//! refused: the trait bound `Vec<u32>: Copy` is not satisfied
//! refused: has type `Vec<u32>` which does not implement `Copy`
//! refused: required by a bound in `luminus_rules::begin`
//! refused: a `#[waits]` function keeps across an `.await` only what is `Copy`: a trial copies its run
//! refused: keep what grows across waits in the world's `Kept`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Datum, Question, ask, waits};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Tenfold(u32);
impl Question for Tenfold {
    type Answer = u32;
}

#[waits]
fn listed(number: u32) -> usize {
    let mut seen = Vec::new();
    seen.push(ask(Tenfold(number)).await.unwrap_or(0));
    seen.push(ask(Tenfold(number + 1)).await.unwrap_or(0));
    seen.len()
}

fn main() {
    let _ = listed;
}
