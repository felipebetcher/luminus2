//! A loop whose body waits over an iterator that is not `Copy`: the loop
//! keeps it across the wait.
//! refused: a loop whose body waits goes over a range, a slice, an array or `indices`: `std::slice::Iter<'_, u32>` is none of them
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Datum, Question, ask, waits};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Tenfold(u32);
impl Question for Tenfold {
    type Answer = u32;
}

#[waits]
fn summed<'w>(items: &'w [u32]) -> u32 {
    let mut total = 0;
    for item in items.iter() {
        total += ask(Tenfold(*item)).await.unwrap_or(0);
    }
    total
}

fn main() {
    let _ = summed;
}
