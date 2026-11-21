//! A waiting call dropped: it runs only where it is awaited.
//! refused: unused `Call` that must be used
//! refused: a waiting call runs only where it is awaited
#![feature(coroutines, coroutine_clone)]
#![deny(unused_must_use)]

use luminus_rules::waits;

#[waits]
fn plain(number: u32) -> u32 {
    number + 1
}

#[waits]
fn forgets(number: u32) -> u32 {
    plain(number);
    number
}

fn main() {
    let _ = forgets;
}
