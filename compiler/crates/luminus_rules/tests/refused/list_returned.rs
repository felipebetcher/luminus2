//! A list returned to the caller: it is freed when the call that made it ends.
//! refused: a waiting function returns no list and no owned value: each is freed when the call that made it ends
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Question, Value, ValueId, Values, ask, waits};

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
fn made(given: Values<u32>) -> Values<u32> {
    let mine: Values<u32> = Values::new(run);
    let asked = ask(Tenfold(1)).await.unwrap_or(0);
    mine.push(run, asked + given.len() as u32);
    mine
}

fn main() {
    let _ = made;
}
