# The records

The record of a block a run keeps for the next: the block with what it
read, taken again where the reads answer the same
(`compiler/architecture.md`, What a run keeps). It holds no store: the
bytes it makes are kept by `luminus_cache` under a key, by whoever wires
the two into a run.

- `naming`: how a record names a block of another run (`BlockName`):
  a block of a module by the module, the first name of a member it
  exports and a disambiguator (`luminus_elaborator`, `Names::block_name`);
  a block of a shape by the hash of its bytes, of the names of what it
  imports and of its key (`shape_key_of`). `Naming` is the shapes a run
  has named, and finds a block by its name in a `Scope`: the names of the
  file in work and the modules of the run it sees.
- `record`: what a record holds of the block and of what it gives, as
  `Elaborated` holds it, written as bytes and taken back. A member of
  another block is a number into one table of names. What a record
  cannot hold is refused where it is made (`Refused`), and a record that
  cannot be taken says why (`Miss`). Taking one shows the kernel the
  block, and the shapes it set apart as shapes.
- `key`: the key a record is kept under, made before the block is
  elaborated: the formats, the compiler's identity, the limits, what the
  file is, the skeleton of the statements with each name of another
  block written as its number in the order of mention
  (`luminus_elaborator::mentions`), and the interface of each member
  mentioned. The texts of the mentions are kept in the record and
  compared when it is verified (`Keyed::texts`).
- `hashes`: the hash of each part of a member a rule reads
  (`luminus_kernel`, `Part`), a mention of another block hashed as the
  name another run finds its member by; made the first time a part of a
  block is asked, its terms over the shared structure, each node once.
- `reads`: each way the elaboration of the block depended on what is
  outside it, as a question and the hash of its answer: a part of a
  member a rule read (and the rules on a member), a name of another
  module, what the block asked of the file and the run
  (`luminus_elaborator`, `outside.rs`), a row of the library a rule
  asked among them, whether rules are in force, and
  whether each block it imports has levels. Each answer is made by the
  one function the elaboration asked (`luminus_elaborator::answers`).
  `verify` reads the head of a record, never its block, the reads in the
  order made, and stops at the first that changed.
- `c_types`: the C type of an external that crosses to C, as words, with
  a stack of its own.
- `words`: the encoding of what a record holds beside the blocks, whose
  reader refuses bytes cut short.

The test that every block of the base and of the programs of `tests/`
is its record read back is `luminus_cli/tests/records.rs`; it hashes
each part of each block and of its copy read back, and of the base in
two runs, and asks that they agree; that a rename and a change of a body leave
the keys of the users as they were and a parameter renamed does not;
that each record verifies in the
run that made it; and that a body changed in a copy of a program drops
the record that unfolded it and keeps those that read only its type.
It writes the counts of the base: the bytes of the records and of their
blocks, the reads of each kind, and the steps a hit saves against the
reads and the nodes hashed to verify.

It depends on `luminus_elaborator`, `luminus_kernel`, `luminus_syntax`,
`luminus_terms`, `luminus_structures`, `luminus_cache` for the type of a
key, and BLAKE3.
