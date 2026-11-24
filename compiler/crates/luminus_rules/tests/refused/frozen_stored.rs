//! Frozen data stored in what rules share, where it would outlive the
//! run's region.
//! refused: lifetime may not live long enough
//! refused: method was supposed to return data with lifetime `'w` but it is returning data with lifetime `'run`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Arena, Kept, Question, Region, Value, ValueId, ask, drive, waits};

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

/// What rules share, with what a run would store there.
struct World<'w> {
    lists: Arena<&'w [u32]>,
}

impl<'run> Reading<'run> {
    #[waits]
    fn stores<'w>(self, world: &'w World<'w>) -> u32 {
        let items = self.region.freeze(&[1, 2]);
        let _ = world.lists.push(items);
        ask(Tenfold(1)).await.unwrap_or(0)
    }
}

fn main() {
    let kept = Kept::new();
    let world = World {
        lists: Arena::new(),
    };
    let world = &world;
    let _ = drive(&kept, (), luminus_rules::Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.stores(world))
    });
}
