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
- `hashes`: the hash of each part of a member a rule reads
  (`luminus_kernel`, `Part`), a mention of another block hashed as the
  name another run finds its member by; made the first time a part of a
  block is asked, its terms over the shared structure, each node once.
- `c_types`: the C type of an external that crosses to C, as words, with
  a stack of its own.
- `words`: the encoding of what a record holds beside the blocks, whose
  reader refuses bytes cut short.

The test that every block of the base and of the programs of `tests/`
is its record read back is `luminus_cli/tests/records.rs`; it hashes
each part of each block and of its copy read back, and of the base in
two runs, and asks that they agree.

It depends on `luminus_elaborator`, `luminus_kernel`, `luminus_syntax`,
`luminus_terms`, `luminus_structures` and BLAKE3.
