# The search for proofs

The search for proofs, over the askers (`luminus_checker_asking`): the
one driver of the deciders and each decider in the module of what it
decides. What it keeps over the block is one part (`SearchKept`), whose
fields are private to this crate; a function that reads it is given the
view of it with the askers' part and the checker (`Searching`), which
whoever holds them lends (`HoldsSearching`). It shows the crates above
the driver, the deciders and the decisions of the table.

- A decider names the goal it is given (`goal.rs`) and the answer it
  gives (`answer.rs`), never an item of the driver (`driver.rs`,
  `table.rs`): it asks the driver back through the door
  (`DriverAbove`). A call written straight up to the driver puts every
  decider back in one knot with it.
- A decider is a module and a line of `TABLE`.

What is written about a module is in the `//!` header of its file.
