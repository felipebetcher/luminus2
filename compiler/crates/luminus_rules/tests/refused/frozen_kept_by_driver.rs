//! Frozen data kept by the driver in a local of its own, past the run.
//! refused: borrowed data escapes outside of closure
//! refused: `root` escapes the closure body here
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
    fn asks(self) -> u32 {
        ask(Tenfold(1)).await.unwrap_or(0)
    }
}

fn main() {
    let kept = Kept::new();
    let mut kept_past: Option<&[u32]> = None;
    let _ = drive(&kept, (), luminus_rules::Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        kept_past = Some(region.freeze(&[1, 2]));
        root.begin(Reading { region }.asks())
    });
    let _ = kept_past;
}
