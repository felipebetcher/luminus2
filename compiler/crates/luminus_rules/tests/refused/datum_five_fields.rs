//! A datum of five fields: the engine holds a datum in one word, of at
//! most four parts, so a wider one is interned in the world and its type
//! holds the handle.
//! refused: a datum is a fieldless enum or a structure of at most four fields, packed in 64 bits
#![feature(coroutines, coroutine_clone)]

use luminus_rules::Datum;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Datum)]
struct Wide(u8, u8, u8, u8, u8);

fn main() {
    let _ = Wide(1, 2, 3, 4, 5);
}
