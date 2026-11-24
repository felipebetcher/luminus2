# `#[waits]` and `#[derive(Identity)]`

The attribute every function that may wait is written with. It makes a
function written with `.await` a call that runs where it is awaited, on
the frame stack of its run (`luminus_rules`, `runs.rs`). `call.rs` writes
the call: a wrapper that keeps the arguments, and the plain function the
call runs, a function for every run, with the lifetimes that keep a
frame from holding what does not outlive it. `waits.rs` makes the body
one coroutine, the writer's statements as written with each `.await` a
start that yields where the callee waits: so rustc checks every borrow of
the body, and the macro decides none.

What a function is for is what it is listed as: a function the listing
names answers a question, and the engine begins its call on a run of its
own (`luminus_rules`, `listing.rs`, `driving.rs`).

`#[derive(Identity)]` (`identity.rs`) gives a structure `PartialEq`,
`Eq` and `Hash` by the identity of each of its parts
(`luminus_structures`, `Identity`), so a structure that holds a handle
with identity and no equality, a value of the checker, is interned and
kept as a key.

It reads and writes the function's syntax tree with `syn` and `quote`,
and points a mistake at the writer's code. What the types refuse of a
waiting function, and the errors that name it, are tested by
`luminus_rules/tests/refused/`. A body that keeps across an `.await`
what is not `Copy` gets two errors: rustc's names the local, and
`KeptAcrossWaits` (`luminus_rules`, `runs.rs`) says what to write in
its place. A closure that borrows a local across one is refused by
rustc alone, "borrow may still be in use when coroutine yields": make
it `move`.
