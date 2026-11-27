# The record of a block, for the piece that wires it

Stage 2, piece 2, on `feat/block-records`. What the record is, how a
run uses it, what it costs, and what is open. Delete it when stage 2
closes.

## How a record names a member of another block

By a stable path, as rustc does (`DefPathHash`: the path of names with
a disambiguator, `rustc-dev-guide`, incremental-compilation-in-detail),
as Lean names a constant by its `Name` and Salsa a tracked struct by a
disambiguator: never by an address and never by content.

- A block of a module is the module's name, the first name of a member
  it exports, and how many blocks of that module before it have that
  name (`Names::block_name`).
- A block of a shape belongs to no module and is named by its content:
  the hash of its bytes, of the names of what it imports and of its key
  (`shape_key_of`), as the kernel tells shapes apart.
- A member is its block and its number there.

In a run no two blocks have one name, so names that are equal name one
member, in every run: the identity of members (which mentions are one)
needs no read of its own, and a hash of a part that names its mentions
so is the same in every run.

Weighed: a name relative to the block's own mentions would keep a
record standing after a rename of what it mentions, but two paths that
met in one run may part in the next, so every resolution of an import
slot would be a read against a table of the blocks reached; and a
content name (Unison) drops every reader of a block whose body
changed. So a rename of a member drops the records that read it, while
the key of each user stays as it was (the key holds interfaces, not
names).

## Using it

All in `luminus_records`; the elaborator's `Elaborated` is what goes in
and what comes out.

- Per run: one `Naming` (shapes named, by address and by name) and one
  `Hashes` (the hash of each part asked, by block). Both key blocks by
  address and hold the `Arc`, so they live as long as the run's blocks.
  Neither is `Sync`: one behind a lock, or one per thread (`Naming`
  names a shape again from the scope on demand; a `Hashes` per thread
  hashes a part once per thread).
- The scope of a block is the `Names` of its file as they stand before
  the block is added, and the `Program` the file was given: the same
  values `elaborate` takes.
- Before elaborating a block: `key(statements, block, scope, limits,
  compiler, naming, hashes)` gives a `Keyed`. `compiler` must change
  with any rule of the compiler: a hash of the executable, or of the
  sources it was built from. The store's key is `keyed.key`.
- `Store::read(&keyed.key)`: for each value, `verify(bytes, &keyed,
  naming, scope, hashes)`; the first that gives `Verified::Holds` is
  taken with `take(bytes, naming, scope, kernel)`, which shows the
  kernel the block, as `elaborate` does, and gives the `Elaborated` to
  add to the names. Then `Store::hit`. A `Miss` from `take` is a miss.
- Otherwise elaborate, and `write(&elaborated, &keyed, naming, scope,
  hashes)`; on `Ok`, `Store::write(&keyed.key, bytes,
  Steps::new(elaborated.steps))`. `Refused` is no record.
- An `Elaborated` taken holds no reads, no names read, no questions and
  no steps: nothing after `Names::add` reads them of a block that
  stood, and `roles_read` only says what a failed block rests on.
- The mode that checks each hit against a real check: elaborate the
  block too and compare as `luminus_cli/tests/records.rs`, `differs`,
  does (the block's shape, its shapes, exports, types, places, roles,
  instances, externals).

## The reads, and where each was missing

| Read | In | Was missing |
|---|---|---|
| A part of a member the rules read, with its hash | read | the hash; `known`, `gives_proof`, `only_when_closed`, the height and the termination of a member of another block were read with no note (now `Kind`); a constructor's type read under `Kind` (now `Type` too); `depth` read under `Type` (now `Kind`) |
| The rules on a member | read | noted only where a tree was found, so a rule given a member later was no change (now noted wherever a rule asks) |
| Whether any rule is in force | read, of the scope | missing |
| A name of another module, and what it stands for | read | what it stands for |
| A name of the file, a path, a root | read | missing (`outside.rs`) |
| A role the elaborator looked up | read | own roles |
| A row of the library a rule asked (`luminus_kernel`, `stated.rs`): a member by the role it is stated in and the member it names, an instance of a judgment or of `View` at a former, `Content`, `List` | read, from the rows asked (`Check::take_rows_asked`, `roles.rs`, `rows_told`) | the rows were `Run::stated`, roles and slots asked through the run, and own roles unnoted |
| An instance at a slot the elaborator asked the table, found or absent | read | missing |
| The names and visibility of a type's constructors | read | missing |
| The C symbol of a declared function of another block | read | missing |
| Parts the elaborator read itself (`cases.rs`, `valid.rs`, `definition.rs`) | read | missing |
| Whether a block imported has levels | read, of the scope | missing |
| The block's source, the file's header, the limits, the formats, the compiler | key | |
| The texts of the mentions | the record, compared at verification | |
| The tuning, the shortcuts | neither | change no answer |
| The roots of the run, the modules below | through the reads of names, paths and roots | |
| The levels of other blocks | neither: the elaborator asks none, and the kernel derives them again when it admits the block taken | |

## What the types refuse and what a check refuses

- A `Member` is made only by a block (`Block::member`), so a number a
  record holds is a member only where the block found has one.
- `Keyed`, `Key` and `Elaborated` from `take` are made only here; an
  `Admitted` only by the kernel, so nothing of a record stands unchecked.
- Refused where a record is made (`Refused`): a block that did not
  stand, one that said anything (a message names what the source names
  where it stands), one that states a rule of computation (its rule is
  asked of the rules in scope where it is declared), and one that names
  a member of a block no name finds.

## The counts, on the base of the library

From `luminus_cli/tests/records.rs`, the dev profile:

Merged with `refactor/kernel-shape` at `7444358f`, where a rule reads a
row of the library itself:

- 1,175 blocks; 1,108 records written (67 refused: lemmas that state a
  rule, blocks that did not stand or said something).
- Bytes: 5.99 MB of records against 2.25 MB of the blocks they hold
  (2.7 times). The reads are most of it: 94,740 reads, 86 a record,
  each its question and 16 bytes of hash.
- Reads by kind: a type 19,196; the kind of a member 18,756; a role
  14,231; the rules on a member 8,684; whether a block has levels
  8,311; a name of the file 5,746; constructors 5,085; whether it acts
  4,566; a body 4,521; a name of another module 1,986; the names of
  constructors 1,218; whether rules are in force 1,108; an instance
  773; a row of the library 527; a root 31; a symbol 1.
- What a hit saves against what it costs: 4,231,877 steps of
  elaboration (3,819 a record) against 94,740 lookups and 240,526
  nodes and starts hashed to verify every record in a run that hashed
  nothing before (217 a record); a run that verifies many records
  hashes each part once.
- Keys: 1,175 blocks under 1,173 keys; one key is shared, by three
  blocks.
- The test costs the suite about 10 s of wall time: the base twice and
  every program once more.

## Open

- A hit after a rename: the names of members are paths of names, so a
  rename drops every record that read the member, and the interface in
  a user's key names the members its type mentions by name too.
- A lemma that states a rule of computation has no record: its rule is
  derived when its block is elaborated (`rule_stands`), with the rules
  in scope; a record of it would keep the order it found, or ask it
  again on a hit.
- The bytes: the names of blocks are written in full in each record;
  a table of names, or a record of a module, would hold them once.
- A record of a module (`Below`, the text of the file) above the
  records of its blocks, as note 08 proposes, so a file that changed
  nothing below verifies once.
