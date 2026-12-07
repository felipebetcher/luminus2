# The checker's state

The bottom layer of the checker over one block: the rules' check and
the parts the checker keeps side by side (`Checker`: `rules`, `here`,
`scope`, `said`, `members`, `cycles`, and the unknowns behind their
door), the lookups of names, roles and instances over them; and what
every layer is made with: the trait of a layer and its brackets
(`CheckerLayer`, `layer!`), the logs of a layer (`logs!`) and its parts
in work (`Context`, `frames!`).

Each part has private fields and its own mark, and the mark of an
attempt names every part (`Checker::mark`). A function reads or changes
a part through the part's methods; what reads two parts is a method of
`Checker` (`error`, `may_write`, `needed`, `main_of_build`). A field
added to a part does not compile until its mark says how it comes back.

What is written about a module is in the `//!` header of its file.
