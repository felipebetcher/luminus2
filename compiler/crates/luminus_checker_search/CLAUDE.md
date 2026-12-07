# The search for proofs

The search for proofs, over the askers (`luminus_checker_asking`): the
one driver of the deciders and each decider in the module of what it
decides. What it keeps over the block is one part (`SearchKept`), whose
fields are private to this crate; a function that reads it is given the
view of it with the askers' part and the checker (`Searching`), which
whoever holds them lends (`HoldsSearching`). It shows the crates above
the driver, the deciders and the decisions of the table.

What is written about a module is in the `//!` header of its file.
