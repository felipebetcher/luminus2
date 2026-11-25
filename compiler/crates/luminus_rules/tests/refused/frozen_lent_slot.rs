//! A callee's frozen data written through a borrow its caller lent: the
//! callee gives back what it froze where it returns, so the caller would
//! read it after. A frame keeps the borrow, and a frame is `Copy`, so it
//! holds no `&mut`.
//! refused: the trait bound `&mut &[u32]: Copy` is not satisfied
//! refused: required by a bound in `luminus_rules::begin`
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
    fn writes(self, slot: &'run mut &'run [u32]) -> u32 {
        *slot = self.region.freeze(&[1, 2]);
        ask(Tenfold(1)).await.unwrap_or(0)
    }

    #[waits]
    fn caller(self) -> u32 {
        let _ = Self::writes;
        0
    }
}

fn main() {
    let kept = Kept::new();
    let _ = drive(&kept, 0_u64, luminus_rules::Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.caller())
    });
}
