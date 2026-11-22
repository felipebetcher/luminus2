//! A call's own list stored in a list its caller gave it: the caller would
//! keep it past the call.
//! refused: lifetime `'given_lists1` defined here
//! refused: function was supposed to return data with lifetime `'given_lists1` but it is returning data with lifetime `'this_call`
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
fn stores(lists: Values<Values<u32>>) -> u32 {
    let mine: Values<u32> = Values::new(run);
    let asked = ask(Tenfold(1)).await.unwrap_or(0);
    mine.push(run, asked);
    lists.push(run, mine);
    asked
}

fn main() {
    let _ = stores;
}
