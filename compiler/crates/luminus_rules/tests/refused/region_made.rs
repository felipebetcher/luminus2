//! A region made by its writer: only a run's root gives one, for the
//! run's own lifetime.
//! refused: associated function `new` is private
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Question, Region, Value, ValueId, ask, waits};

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

/// What a run's frames read through: its region, as the driver gives it.
#[derive(Clone, Copy)]
struct Reading<'run> {
    region: Region<'run>,
}

impl<'run> Reading<'run> {
    #[waits]
    fn asks(self) -> u32 {
        ask(Tenfold(1)).await.unwrap_or(0)
    }
}

fn main() {
    let made: Region<'static> = Region::new();
    let _ = Reading { region: made }.asks();
}
