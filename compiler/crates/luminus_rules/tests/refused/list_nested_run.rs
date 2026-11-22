//! A list handed to a nested run: a run counts its lists from its own floor.
//! refused: a list or a region cannot be handed to a nested run
//! refused: holds a `Values`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Kept, Question, Value, ValueId, Values, ask, drive, waits};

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
fn reads(list: Values<u32>) -> u32 {
    ask(Tenfold(list.len(run) as u32)).await.unwrap_or(0)
}

#[waits]
fn nests<'k>(kept: &'k Kept) -> u32 {
    let list: Values<u32> = Values::new(run);
    let _ = drive(kept, (), u64::MAX, |root| root.begin(reads(list)));
    0
}

fn main() {
    let _ = nests;
}
