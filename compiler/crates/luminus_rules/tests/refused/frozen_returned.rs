//! Frozen data returned from a run to its driver: it lives as long as
//! the run's region, which ends with the run.
//! refused: lifetime may not live long enough
//! refused: returning this value requires that `'1` must outlive `'2`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Datum, Kept, Question, Region, ask, drive, waits};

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

impl<'run> Reading<'run> {
    #[waits]
    fn frozen(self) -> &'run [u32] {
        let items = self.region.freeze(&[1, 2]);
        let _ = ask(Tenfold(1)).await;
        items
    }
}

fn main() {
    let kept = Kept::new();
    let _ = drive(&kept, (), luminus_rules::Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.frozen())
    });
}
