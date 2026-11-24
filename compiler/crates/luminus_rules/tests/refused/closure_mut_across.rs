//! A closure that changes a local, kept across an `.await`: it holds a
//! `&mut`, which is not `Copy`.
//! refused: the trait bound `&mut u32: Copy` is not satisfied
//! refused: a `#[waits]` function keeps across an `.await` only what is `Copy`: a trial copies its run
//! refused: a closure kept across an `.await` is `move`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Question, Value, ValueId, ask, waits};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Tenfold(u32);
impl Value for Tenfold {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Self {
        Tenfold(u64::of(id) as u32)
    }
}
impl Question for Tenfold {
    type Answer = u32;
    fn join(self, first: u32, _: u32) -> Option<u32> {
        Some(first)
    }
}

#[waits]
fn counted(number: u32) -> u32 {
    let mut count = 0;
    let mut bump = |by: u32| count += by;
    bump(ask(Tenfold(number)).await.unwrap_or(0));
    bump(ask(Tenfold(number + 1)).await.unwrap_or(0));
    count
}

fn main() {
    let _ = counted;
}
