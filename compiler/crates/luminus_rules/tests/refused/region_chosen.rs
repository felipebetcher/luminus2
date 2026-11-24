//! A reader whose region's lifetime its caller chooses: a run's root
//! gives its region for the run's own lifetime, which outlives nothing
//! the caller can name.
//! refused: type annotation requires that `'1` must outlive `'static`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Kept, Question, Region, Value, ValueId, ask, drive, waits};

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
    let kept = Kept::new();
    let _ = drive(&kept, (), luminus_rules::Fuel::calls(u64::MAX), |root| {
        let reading: Reading<'static> = Reading {
            region: root.region(),
        };
        root.begin(reading.asks())
    });
}
