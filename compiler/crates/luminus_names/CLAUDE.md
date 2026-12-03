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

## Modules

- `attribute_names`: the attributes of the language by name, and what
  the syntax alone says of each: whether it puts its definition in a
  table read where no name shows it, which the finder of blocks and the
  checker's table of attributes both read.
- `blocks`: the statements of a file grouped into blocks, and the paths a
  file writes from a root.
- `marks`: what the prefixes at the head of a node say, read in one
  place.
- `names`: the names of a file, the module a file is once checked, and
  the modules of a run; what a block gives them (`CheckedBlock`), which
  holds the `Admitted` of the block where it stood, and its block bare
  where it did not; and what a file reaches holds below it (`Below`),
  the cells of static memory of the program among it, which `main` is
  entered under.
- `operations`: the operations of numbers the language reads by the
  traits of the prelude: what a field of an instance holds (`Held`,
  `HELD`), what an operator stands for (`Operation`, `Relation`) and the
  function of each (`FUNCTIONS`). Which member is each at a number of the
  language is a fact of the run: the first block of a file or module to
  read it gives it (`CheckedBlock::operations`), and the file and the run
  hold it (`Names::operation_of`, `Program::operation_of`), which the
  checker's printer writes as an operator.
- `outside`: what a block asks of what is outside it beside the parts
  the rules read and the names of other modules: a name of the file, a
  path, a root, a role, an instance at a slot the checker asks the
  table, the constructors of a `type` of another block, the symbol of a
  declared function, and whether the block of a shape it writes is held
  by an earlier block of the file or a module below it (`shape`, never a
  module it does not reach); and the one function that answers each.
- `role_table`: the roles the compiler reads (`Role`, one closed list
  written by `roles!`, a row for each with every fact the compiler reads
  of it: the type it is read at, what the rules know it as, how the
  rules read the constructors of its type and the operator a call of it
  is written as), and the run's table of their declarations (`Roles`,
  `declared`).
