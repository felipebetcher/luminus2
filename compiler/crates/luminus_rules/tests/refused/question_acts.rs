//! A question's function that makes a hole: what acts (`Acting`) is made
//! by the engine alone, and handed only to the function of an action, so a
//! question's function has none to hand `hole`, and cannot make one.
//! refused: cannot initialize a tuple struct which contains private fields
#![feature(coroutines, coroutine_clone)]

use luminus_rules::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Makes;

impl Value for Makes {
    fn id(self) -> ValueId {
        ().id()
    }
    fn of(_: ValueId) -> Makes {
        Makes
    }
}

impl Question for Makes {
    type Answer = Cell;
    fn join(self, first: Cell, _: Cell) -> Option<Cell> {
        Some(first)
    }
}

#[waits]
fn makes(_: Makes, _: &Kept) -> Result<Cell, Refusal> {
    Ok(hole(Acting(()), ()).await)
}

fn main() {
    let _ = Nothing.answer(makes);
}
