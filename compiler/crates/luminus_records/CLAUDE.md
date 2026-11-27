# The records

The record of a block a run keeps for the next: the block with what it
read, taken again where the reads answer the same
(`compiler/architecture.md`, What a run keeps). It holds no store: the
bytes it makes are kept by `luminus_cache` under a key, and a run of
`luminus_cli` wires the two (`luminus_cli`, `records.rs`).

- `naming`: how a record names a block of another run (`BlockName`):
  a block of a module by the module, the first name of a member it
  exports and a disambiguator (`luminus_elaborator`, `Names::block_name`);
  a block of a shape by the hash of its bytes, of the names of what it
  imports and of its key (`shape_key_of`). `Naming` is the shapes a run
  has named, and finds a block by its name in a `Scope`: the names of the
  file in work and the modules of the run it sees.
- `record`: what a record holds of the block and of what it gives, as
  `Elaborated` holds it, written as bytes and taken back. A member of
  another block is a number into one table of names, and a statement
  its place among the statements of the block, read back through the
  block where it stands now. What a record cannot hold is refused where
  it is made (`Refused`), and a record that cannot be taken says why
  (`Miss`). Taking one shows the kernel the block, and the shapes it set
  apart as shapes.
- `key`: the key a record is kept under, made before the block is
  elaborated: the formats, the compiler's identity, the limits and the
  tuning but its switch of records, what the file is, the skeleton of
  the statements with each name of another block written as its number
  in the order of mention (`luminus_elaborator::mentions`), and the
  interface of each member mentioned. The texts of the mentions are kept
  in the record and compared when it is verified (`Keyed::texts`), and
  where the statements of the block stand in its file is beside the key
  (`Keyed`).
- `hashes`: the hash of each part of a member a rule reads
  (`luminus_kernel`, `Part`), a mention of another block hashed as the
  name another run finds its member by; made the first time a part of a
  block is asked, its terms over the shared structure, each node once.
- `reads`: each way the elaboration of the block depended on what is
  outside it (an elaboration that kept no reads has no record,
  `Refused::Unread`), as a question and the hash of its answer: a part of a
  member a rule read (and the rules on a member), a name of another
  module, what the block asked of the file and the run
  (`luminus_elaborator`, `outside.rs`), a row of the library a rule
  asked among them, whether a shape the block writes is held by an
  earlier block of the file or a module below it, whether rules are in
  force, and whether each block it imports has levels. Each answer is made by the
  one function the elaboration asked (`luminus_elaborator::answers`).
  `verify` reads the head of a record, never its block, the reads in the
  order made, and stops at the first that changed (`Unheld`).
- `c_types`: the C type of an external that crosses to C, as words, with
  a stack of its own.
- `words`: the encoding of what a record holds beside the blocks, whose
  reader refuses bytes cut short.

By the types, a record is taken only once it holds: `verify` gives a
`Holding`, which no one else makes, of the scope it was verified in,
and `take` takes only a `Holding`. `take` decodes the block and gives an
`Elaborated` only once the kernel admits it, which only the kernel's
`Admitted` makes (`Elaborated::admitted_as`), and `write` writes only
the record of one that holds an `Admitted`. `parting` says where two
records of one key first differ, a read or a part of what the blocks
give: a run with the switch of records off holds each record that holds
against the record of the block elaborated again, which must be the
same bytes.

The test that every block of the base and of the programs of `tests/`
is its record read back is `luminus_cli/tests/records.rs`; it hashes
each part of each block and of its copy read back, and of the base in
two runs, and asks that they agree; that a rename and a change of a body leave
the keys of the users as they were and a parameter renamed does not;
that each record verifies in the
run that made it; that a body changed in a copy of a program drops
the record that unfolded it and keeps those that read only its type;
that a block moved in its file is taken where it stands now; that
the base checked again takes every record it wrote; and that a record
that holds is what elaborating gives where a module the file does not
reach wrote its shape first, or the blocks it reads state other ranks.
It writes the counts of the base: the bytes of the records and of their
blocks, the reads of each kind, and the steps a hit saves against the
reads and the nodes hashed to verify.

It depends on `luminus_elaborator`, `luminus_kernel`, `luminus_syntax`,
`luminus_terms`, `luminus_structures`, `luminus_cache` for the type of a
key, and BLAKE3.
