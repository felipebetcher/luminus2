# The checker's state

The bottom layer of the checker over one block: the rules' check and
the checker's own state side by side (`Checker`: `rules` and `state`),
the scope, the unknowns and what waits on them, the logs, and the
lookups of names, roles and instances; and what every layer is made
with: the trait of a layer and its brackets (`CheckerLayer`, `layer!`), the
logs of a layer (`logs!`) and its parts in work (`Context`,
`frames!`). The crates above read the state by a method each and change
it by one method each; its fields are private to this crate.

What is written about a module is in the `//!` header of its file.
