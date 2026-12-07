# The goals of the search for proofs

What every decider is given and answers, below the deciders and the
driver: the goal and its door up to the driver (`DriverAbove`), the
answer, the messages a failure makes late, what the search keeps over
the block (`SearchKept`) and its view (`Searching`).

- The crates above are the deciders and the driver, so an item they
  share is `pub` here. A type that holds an invariant keeps its fields
  private and is made by its own functions, so a decider above cannot
  forge an answer or a kept log. `SearchKept` is made only by the driver
  (`driver::search_kept`), and its logs are read and written through its
  methods.
- No item here names a decider or the driver: a call down to them is a
  line of the door.

What is written about a module is in the `//!` header of its file.
