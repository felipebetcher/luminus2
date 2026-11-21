//! A waiting call used as its value: a call is a value that runs only
//! where it is awaited.
//! refused: expected `u32`, found `Call<_>`
#![feature(coroutines, coroutine_clone)]

use luminus_rules::waits;

#[waits]
fn plain(number: u32) -> u32 {
    number + 1
}

#[waits]
fn forgets(number: u32) -> u32 {
    let value: u32 = plain(number);
    value
}

fn main() {
    let _ = forgets;
}
