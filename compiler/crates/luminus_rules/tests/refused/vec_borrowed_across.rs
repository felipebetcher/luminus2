//! A slice of a local `Vec` kept across an `.await`: the `Vec` is kept
//! with it, and a frame holds no owner. Freeze it first.
//! refused: the trait bound `Vec<u32>: Copy` is not satisfied
//! refused: yield occurs here, with `items` maybe used later
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Datum, Question, Region, ask, waits};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Tenfold(u32);
impl Question for Tenfold {
    type Answer = u32;
}

/// What a run's frames read through: its region, as the driver gives it.
#[derive(Clone, Copy)]
struct Reading<'run> {
    region: Region<'run>,
}

impl<'run> Reading<'run> {
    #[waits]
    fn sums(self) -> u32 {
        let items = vec![1_u32, 2];
        let slice = &items[..];
        let asked = ask(Tenfold(1)).await.unwrap_or(0);
        asked + slice[0]
    }
}

fn main() {
    let _ = Reading::sums;
}
