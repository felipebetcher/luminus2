//! A name the macro binds, written by the body: the macro's bindings are
//! its own, so the body reaches the run only through what it declared.
//! refused: cannot find value `run` in this scope
#![feature(coroutines, coroutine_clone)]

use luminus_rules::waits;

#[waits]
fn reads_the_run() -> u32 {
    run.state(|count: &mut u32| *count)
}

fn main() {
    let _ = reads_the_run();
}
