//! A datum of three fields: the engine holds a datum in one word, of one
//! or two parts, so a wider one is interned in the world and its type
//! holds the handle.
//! refused: a datum is a fieldless enum or a structure of one or two fields
#![feature(coroutines, coroutine_clone)]

use luminus_rules::Datum;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Datum)]
struct Wide(u32, u32, u32);

fn main() {
    let _ = Wide(1, 2, 3);
}
