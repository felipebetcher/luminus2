//! A cell frozen: the copies of a paused run would see each other's
//! changes through what they share.
//! refused: nor frozen by a run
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
    fn counts<'w>(self, counter: &'w std::cell::RefCell<u32>) -> u32 {
        let shared = self.region.freeze(&[counter]);
        let asked = ask(Tenfold(1)).await.unwrap_or(0);
        *shared[0].borrow_mut() += asked;
        asked
    }
}

fn main() {
    let _ = Reading::counts;
}
