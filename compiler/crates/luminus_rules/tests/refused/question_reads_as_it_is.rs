//! A question's function that reads a hole as it is: the read reads an
//! absence where no barrier is, so only an action that declares it reads
//! one is handed what makes it (`Absence`), and a question's function has
//! none. A question reads by thresholds alone, so its answer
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
    Ok(as_it_is::<Cell>(Absence(Acting(())), hole)
        .await
        .unwrap_or(hole.cell()))
}

fn main() {
    let _ = Nothing.answer(reads);
}
