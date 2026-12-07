# The checker's state

The checker over one block, below every crate of it: the rules' check
and the parts the checker keeps side by side (`Checker`: `rules`,
`here`, `scope`, `said`, `members`, `cycles`, and the unknowns behind
their door), the lookups of names, roles and instances over them; and
what every crate of the checker is made with: the trait of whoever
holds the checker and the brackets over it (`HoldsChecker`), the logs
(`logs!`) and the parts in work (`Context`, `frames!`).

Each part has private fields and its own mark, and the mark of an
attempt names every part (`Checker::mark`). A function is given the
part it reads, or the `Checker` where it reads several; what reads two
parts is a method of `Checker` (`error`, `may_write`, `needed`,
`main_of_build`). A field added to a part does not compile until its
mark says how it comes back. Nothing here names a crate above: code of
one runs inside a bracket generic over its holder.

What is written about a module is in the `//!` header of its file.
