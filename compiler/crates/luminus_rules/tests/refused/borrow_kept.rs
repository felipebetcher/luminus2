//! A frame that keeps a borrow its caller lends: the borrow may end, or
//! the run be taken up elsewhere, while the frame waits.
//! refused: lifetime `'lent_item` defined here
//! refused: ^^^^^ function was supposed to return data with lifetime `'this_call` but it is returning data with lifetime `'lent_item`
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
fn keeps(item: &u32) -> u32 {
    let asked = ask(Tenfold(1)).await.unwrap_or(0);
    asked + *item
}

fn main() {
    let _ = keeps;
}
