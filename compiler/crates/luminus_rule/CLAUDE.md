# `#[waits]` and the derives `Identity`, `ContentOrder`, `Datum`, `OnDisk` and `PlacedNowhere`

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
kept as a key. The expansion names `::luminus_structures`.

`#[derive(ContentOrder)]` (`content_order.rs`) gives a type
`ContentOrder` (`luminus_structures`, `content.rs`): an enum's variant
by its position in the declaration, then the fields in the order
written, each by its own order. A type parameter is bound by
`ContentOrder` and a field type never is, which would send the trait
solver in a circle. A field marked `#[store]` names the local store the
fields after it hold handles of (a term or a site of the block a source
names, `NamesLocalStore`): they compare inside it, and only where the
two names were equal. A type with a field that has no order derives
`Identity` alone. The expansion names `::luminus_structures`.

`#[derive(Datum)]` (`datum.rs`) gives `luminus_rules::Datum` its
`Parts` and the two functions between a datum and its parts: a fieldless
enum is its position, in the smallest of `u8`, `u16` and `u32` that
holds it; a structure of no field is `()`, of one field the parts of
that field, of two to four fields the tuple of their parts. The parts
pack into one 64-bit word, and a wider datum is refused when its word
is made (`luminus_rules`, `datum.rs`). Any other type is refused at its
name. It writes no word and no id, so only
`luminus_rules` makes a datum from a number. The expansion names
`::luminus_rules`.

`#[derive(OnDisk)]` (`on_disk.rs`) writes a type as bytes and reads it
back (`luminus_structures`, `disk.rs`): a structure its fields in the
order written, an enum the position of its variant and then its fields.
A type parameter is bound by `OnDisk`, a field type never is. The
expansion names `::luminus_structures`, which gives the derive on.

`#[derive(PlacedNowhere)]` (`placed_nowhere.rs`) gives a question or an
action `luminus_rules::Placed` in every world, with no place: one line on
the type, for what is about no node of the source. A type about a node
writes its `Placed` by hand; one that writes neither is not listed, so a
type stands nowhere only where it says so. The expansion names
`::luminus_rules`.

It reads and writes the function's syntax tree with `syn` and `quote`,
and points a mistake at the writer's code. What the types refuse of a
waiting function, and the errors that name it, are tested by
`luminus_rules/tests/refused/`. A body that keeps across an `.await`
what is not `Copy` gets two errors: rustc's names the local, and
`KeptAcrossWaits` (`luminus_rules`, `runs.rs`) says what to write in
its place. A closure that borrows a local across one is refused by
rustc alone, "borrow may still be in use when coroutine yields": make
it `move`.
