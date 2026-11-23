//! A question's function that reads the value a hole is settled at: the read reads an absence (a hole with no value answers none),
//! so only what acts (`Acting`) makes it, and a question's function has
//! none to hand it. A question reads by thresholds alone, so its answer
//! holds wherever what it read holds.
//! refused: cannot initialize a tuple struct which contains private fields
#![feature(coroutines, coroutine_clone)]

use luminus_rules::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Reads;

impl Value for Reads {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Reads {
        Reads
    }
}

impl Question for Reads {
    type Answer = Cell;
    fn join(self, first: Cell, _: Cell) -> Option<Cell> {
        Some(first)
    }
}

#[waits]
fn reads(_: Reads, _: &Kept) -> Result<Cell, Refusal> {
    let hole = Cell::new(0, CellKind::Hole).hole().expect("a hole");
    Ok(settled_value::<Cell>(Acting(()), hole)
        .await
        .unwrap_or(hole.cell()))
}

fn main() {
    let _ = Nothing.answer(reads);
}
