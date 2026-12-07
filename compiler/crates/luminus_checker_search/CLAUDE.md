# The search for proofs: the driver

The driver of the deciders (`driver.rs`), its table (`table.rs`), the
deciders that ask the driver straight (cases, contradiction, one
constructor) and the report of a goal not proved. The goals, the decided
theories and the propositions are the crates below it
(`luminus_checker_goals`, `luminus_checker_theories`,
`luminus_checker_propositions`).

- A decider below this crate reaches the driver only through the door
  its goal carries (`DriverAbove`), which the driver fills where it makes
  the part (`driver::search_kept`). A decider that needs a call the door
  does not have gets a line of the door, not an edge up.
- A decider is a module and a line of `TABLE`.

What is written about a module is in the `//!` header of its file.
