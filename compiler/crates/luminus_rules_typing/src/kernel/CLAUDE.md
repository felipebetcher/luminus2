# Kernel

What every rule of typing reads and makes: `Typed` and its makers, the
layer and what it keeps, the open entries, the scope of a sequence, what
a rule asks of a type, the steps a driver advances, a value written back
as a term, and what may not end.

- The folders after this one, `cells/`, `forms/` and `finished/`, read
  this one. A call from here into one of them makes a cycle of concepts:
  a rule that the kernel needs belongs here, and a need the kernel has
  of a folder after it is stated here, as a trait that folder
  implements, and not called by its name.
- The makers of `Typed` and of the steps stay private to the crate
  (`luminus_rules_typing/CLAUDE.md`, The seal): a maker made `pub` is
  reachable from every crate above through the chain of layers.
