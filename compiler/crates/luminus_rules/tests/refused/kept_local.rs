//! A borrow of a local kept across a wait: a frame moves, so it cannot
//! point into itself. rustc refuses it at the wait.
//! refused: borrow may still be in use when coroutine yields
//! refused: possible yield occurs here
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Datum, Question, ask, waits};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Tenfold(u32);
impl Question for Tenfold {
    type Answer = u32;
}

#[waits]
fn keeps(number: u32) -> u32 {
    let local = number + 1;
    let borrowed = &local;
    let asked = ask(Tenfold(1)).await.unwrap_or(0);
    let again = ask(Tenfold(2)).await.unwrap_or(0);
    asked + again + *borrowed
}

fn main() {
    let _ = keeps;
}
