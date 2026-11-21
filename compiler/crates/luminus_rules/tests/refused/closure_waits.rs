//! An `.await` inside a closure: a closure runs as plain code.
//! refused: a closure cannot wait: it runs as plain code. Write a loop, or a `#[waits]` function
#![feature(coroutines, coroutine_clone)]

use luminus_rules::waits;

#[waits]
fn plain(number: u32) -> u32 {
    number + 1
}

#[waits]
fn mapped(number: u32) -> u32 {
    let each = |value: u32| plain(value).await;
    each(number)
}

fn main() {
    let _ = mapped;
}
