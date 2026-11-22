//! `run` read before an `.await` in the same expression: the argument is
//! a copy made before the wait and used after it, when the run may be on
//! another thread. The writer awaits first, then names `run`.
//! refused: a `Run` is not kept across an `.await`: `luminus_rules::Run<'_, '_>` holds one
//! refused: yield occurs here, with `run` maybe used later
#![feature(coroutines, coroutine_clone)]

use luminus_rules::{Question, Value, ValueId, Values, ask, waits};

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

#[waits]
fn listed(number: u32) -> usize {
    let list = Values::new(run);
    list.push(run, ask(Tenfold(number)).await.unwrap_or(0));
    list.len(run)
}

fn main() {
    let _ = listed;
}
