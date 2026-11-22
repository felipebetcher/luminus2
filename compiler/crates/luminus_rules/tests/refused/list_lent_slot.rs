//! A call's own list written through a borrow its caller lent: the caller
//! would keep it past the call.
//! refused: argument requires that `'call` must outlive `'given_slot`
//! refused: lifetime `'given_slot` defined here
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
fn writes(slot: &mut Values<u32>) -> u32 {
    let mine: Values<u32> = Values::new(run);
    *slot = mine;
    ask(Tenfold(1)).await.unwrap_or(0)
}

fn main() {
    let _ = writes;
}
