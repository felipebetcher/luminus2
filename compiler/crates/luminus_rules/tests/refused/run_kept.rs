//! A copy of `run` kept across an `.await`: the run may go on on another
//! thread after it, and the copy holds the address of the stacks of the
//! thread before.
//! refused: a `Run` is not kept across an `.await`: `luminus_rules::Run<'_, '_>` holds one
//! refused: has type `luminus_rules::Run<'_, '_>` which does not implement `HoldsNoRun`
//! refused: each `.await` hands `run` anew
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
fn counted(number: u32) -> usize {
    let before = run;
    let asked = ask(Tenfold(number)).await.unwrap_or(0);
    let list = Values::of(before, &[asked]);
    list.len(run)
}

fn main() {
    let _ = counted;
}
