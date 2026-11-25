//! A closure that reads a local, kept across an `.await`: it borrows the
//! local, and a frame moves, so it cannot point into itself. rustc
//! refuses the borrow at the wait, by its own words; the closure is
//! `move`, so it holds a copy of the local.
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
fn offset(number: u32) -> u32 {
    let base = number + 1;
    let shifted = |by: u32| base + by;
    let asked = ask(Tenfold(number)).await.unwrap_or(0);
    shifted(asked)
}

fn main() {
    let _ = offset;
}
