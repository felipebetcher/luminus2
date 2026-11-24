//! A type that holds a borrow claimed to hold none, so a call returning it
//! would give back what it points to: the trait is the executor's alone.
//! refused: cannot find trait `HoldsNoBorrow` in crate `luminus_rules`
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

struct Claimed<'run>(&'run [u32]);

unsafe impl luminus_rules::HoldsNoBorrow for Claimed<'_> {}

impl<'run> Reading<'run> {
    #[waits]
    fn caller(self) -> u32 {
        let claimed = Claimed(self.region.freeze(&[1, 2]));
        ask(Tenfold(1)).await.unwrap_or(0) + claimed.0[0]
    }
}

fn main() {
    let kept = Kept::new();
    let _ = drive(&kept, 0_u64, luminus_rules::Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.caller())
    });
}
