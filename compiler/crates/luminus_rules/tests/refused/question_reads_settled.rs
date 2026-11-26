//! A question's function that reads the value a hole is settled at: the
//! read reads an absence (a hole with no value answers none), so only
//! what acts (`Acting`) makes it, and a question's function has none to
//! hand it. A question reads by thresholds alone, so its answer holds
//! wherever what it read holds.
//! refused: cannot initialize a tuple struct which contains private fields
#![feature(coroutines, coroutine_clone)]

use luminus_rules::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Datum)]
struct Reads(Hole);

impl Question for Reads {
    type Answer = u32;
}

impl Placed<Kept> for Reads {
    fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

#[waits]
fn reads(question: Reads, _: &Kept) -> Result<u32, Refusal> {
    Ok(settled_value::<u32>(Acting(()), question.0)
        .await
        .unwrap_or(0))
}

fn main() {
    let _ = Nothing.answer(reads);
}
