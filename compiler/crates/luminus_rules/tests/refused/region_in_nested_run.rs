//! A region handed to a nested run, which freezes in a region of its own.
//! refused: a region cannot be handed to a nested run: `luminus_rules::Region<'run>` holds a `Region`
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

    #[waits]
    fn nests(self) -> u32 {
        let kept = Kept::new();
        let outer = self;
        let _ = drive(&kept, (), luminus_rules::Fuel::calls(u64::MAX), |root| {
            let _ = outer.region.freeze(&[1]);
            root.begin(
                Reading {
                    region: root.region(),
                }
                .asks(),
            )
        });
        self.asks().await
    }
}

fn main() {
    let _ = Reading::nests;
}
