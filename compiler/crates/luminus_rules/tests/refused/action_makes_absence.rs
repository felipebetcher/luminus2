//! An action's function, handed what acts (`Acting`), that makes what
//! reads a hole as it is: only the engine makes an `Absence`, for the
//! function of an action that declares it reads one (`ReadsAbsence`).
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

impl Action for Reads {}

#[waits]
fn reads(_: Reads, acting: Acting, _: &Kept) -> Result<(), Refusal> {
    let hole = Cell::new(0, CellKind::Hole).hole().expect("a hole");
    let _: Option<Cell> = as_it_is(Absence(acting), hole).await;
    Ok(())
}

fn main() {
    let _ = Nothing.perform(reads);
}
