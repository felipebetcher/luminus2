//! An action whose type does not declare that it reads an absence, listed
//! to be handed what reads a hole as it is: the engine hands an `Absence`
//! only to the function of an action that declares it (`ReadsAbsence`),
//! the unifier's, since only a rule that tells what every later filling
//! keeps may read a hole as it is.
//! refused: the trait bound `Reads: ReadsAbsence` is not satisfied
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
fn reads(_: Reads, absence: Absence, _: &Kept) -> Result<(), Refusal> {
    let hole = Cell::new(0, CellKind::Hole).hole().expect("a hole");
    let _: Option<Cell> = as_it_is(absence, hole).await;
    Ok(())
}

fn main() {
    let _ = Nothing.perform_reading_absence(reads);
}
