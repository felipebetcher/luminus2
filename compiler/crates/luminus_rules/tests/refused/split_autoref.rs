//! A borrow made by a method's autoref in the plain part, read after the
//! split: the macro sees no `&`, so it splits there, and the coroutine
//! would keep the borrow of a local of the plain part. The body as one
//! coroutine would accept it, since the borrow ends before the wait.
//! Writing the borrow as `&local[0]` lets the macro see it and keep the
//! body one coroutine.
//! refused: `local` does not live long enough
//! refused: `local` is borrowed for `'call`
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
fn first(number: u32) -> u32 {
    let local = [number, number + 1];
    let first = local.first().expect("an item");
    let total = *first + ask(Tenfold(number)).await.unwrap_or(0);
    total
}

fn main() {
    let _ = first;
}
