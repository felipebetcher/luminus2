//! Frozen data kept in the run's state: a call gives back what it froze
//! where it returns, and the state outlives it. The state is `'static`.
//! refused: assignment requires that `'run` must outlive `'static`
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
    fn caller(self) -> u32 {
        let items = self.region.freeze(&[1, 2]);
        self.region
            .state(|kept: &mut Option<&'static [u32]>| *kept = Some(items));
        ask(Tenfold(1)).await.unwrap_or(0)
    }
}

fn main() {
    let kept = Kept::new();
    let _ = drive(&kept, 0_u64, luminus_rules::Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.caller())
    });
}
