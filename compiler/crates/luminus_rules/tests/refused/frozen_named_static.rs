//! Frozen data written as `'static`: the region's lifetime is the run's,
//! which the writer cannot choose.
//! refused: type annotation requires that `'run` must outlive `'static`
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
    fn kept(self) -> u32 {
        let items: &'static [u32] = self.region.freeze(&[1, 2]);
        ask(Tenfold(items[0])).await.unwrap_or(0)
    }
}

fn main() {
    let _ = Reading::kept;
}
