//! An iterator kept across an `.await`: it is not `Copy`, so the run
//! cannot be copied. A loop whose body waits goes over `indices`.
//! refused: has type `Map<std::slice::Iter<'_, u32>
//! refused: a `#[waits]` function keeps across an `.await` only what is `Copy`: a trial copies its run
//! refused: a loop whose body waits goes over `indices`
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
fn summed<'w>(items: &'w [u32]) -> u32 {
    let mut total = 0;
    let mut doubled = items.iter().map(|item| item * 2);
    while let Some(item) = doubled.next() {
        total += ask(Tenfold(item)).await.unwrap_or(0);
    }
    total
}

fn main() {
    let _ = summed;
}
