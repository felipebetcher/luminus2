//! Frozen data written with the lifetime of what rules share: the
//! region's lifetime is the run's, which is shorter.
//! refused: method was supposed to return data with lifetime `'w` but it is returning data with lifetime `'run`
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

/// What rules share.
struct World {
    first: u32,
}

impl<'run> Reading<'run> {
    #[waits]
    fn kept<'w>(self, world: &'w World) -> u32 {
        let items: &'w [u32] = self.region.freeze(&[world.first]);
        ask(Tenfold(items[0])).await.unwrap_or(0)
    }
}

fn main() {
    let _ = Reading::kept;
}
