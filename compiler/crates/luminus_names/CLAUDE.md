# The names

What a block is read from, below the checker: the statements of a file
grouped into blocks and the paths a file writes from a root, the names
of a file, the module a file is once checked and the modules of a run,
what a block asks of what is outside it, what the prefixes at the head
of a node say, the roles the compiler reads with the run's table of
their declarations, and the operations of numbers. Nothing here takes the checker's state: the checker
and the command read it, and a run builds its `Program` and `Roles`
from it before any block is checked. Terms are read through
`luminus_rules::terms`, which builds none. What is public is what the
checker and the command use, and nothing more; `Names` and `Module`,
which hold what the blocks added keep consistent, are read through
their methods, and a record a run passes along has its fields open.
