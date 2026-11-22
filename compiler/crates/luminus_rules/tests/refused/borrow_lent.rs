//! A borrow of a caller's local lent to a call whose frame keeps it: the
//! local lives no longer than the caller's frame.
//! refused: `local` does not live long enough
//! refused: borrowed for `'this_run`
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
fn keeps<'a>(item: &'a u32) -> u32 {
    let asked = ask(Tenfold(1)).await.unwrap_or(0);
    asked + *item
}

#[waits]
fn lends(number: u32) -> u32 {
    let local = number + 1;
    keeps(&local).await
}

fn main() {
    let _ = lends;
}
