//! Frozen data written with the lifetime of what rules share: the
//! region's lifetime is the run's, which is shorter.
//! refused: method was supposed to return data with lifetime `'w` but it is returning data with lifetime `'run`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Datum, Question, Region, ask, waits};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Tenfold(u32);
impl Question for Tenfold {
    type Answer = u32;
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
