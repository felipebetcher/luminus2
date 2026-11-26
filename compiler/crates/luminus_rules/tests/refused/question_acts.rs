//! A question's function that makes a hole: what acts (`Acting`) is made
//! by the engine alone, and handed only to the function of an action, a
//! choice, the equation and a block's try, so a question's function has
//! none to hand `hole`, and cannot make one.
//! refused: cannot initialize a tuple struct which contains private fields
#![feature(coroutines, coroutine_clone)]

use luminus_rules::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Makes;

impl Datum for Makes {
    type Parts = ();
    fn parts(self) {}
    fn from_parts((): ()) -> Makes {
        Makes
    }
}

impl Question for Makes {
    type Answer = Hole;
}

impl Placed<Kept> for Makes {
    fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

/// What the maker says of the hole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Datum)]
struct Said(u32);

impl ContentOrder for Said {
    fn content_cmp(&self, other: &Said, _: &Contents<'_>) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

impl Description<Kept> for Said {
    type Made = Hole;
    fn place(self, _: &Kept, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

#[waits]
fn makes(_: Makes, _: &Kept) -> Result<Hole, Refusal> {
    Ok(hole::<Kept, Said>(Acting(()), Said(0)).await)
}

fn main() {
    let _ = Nothing.answer(makes);
}
