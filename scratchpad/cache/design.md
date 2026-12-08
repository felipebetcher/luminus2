# The cache of the compiler

A design from counts and reading. Nothing of it is built. The counts
are of `6828d7efd`. The scripts that made them are in this folder
(Prototypes, at the end).

## The bottom line

- **The unit is the module first, then the block.** A record is a
  whole check: of a file, then of a block inside it. Nothing finer.
  The deciders' goals repeat by shape, but a key for them costs what
  deciding costs.
- **The key is content.** It is the text, the identities of what the
  text reaches, the identity of the compiler, the limits of the check
  with its tuning, and the target. It holds no path, no address, no
  time and no order of work.
- **A proof that changes leaves its readers alone.** A lemma never
  unfolds (`theory.md`, Lemmas). So the identity a reader keys on is
  the lemma's interface, not its proof. Measured on the library: an
  edit of a lemma's proof redoes 0.01 s at block grain, against 3.57 s
  with no such cut.
- **The store is `luminus_cache`, as it is.** It is one SQLite file in
  WAL mode, with GDSF eviction under a byte limit. Its 18 tests pass.
  The old compiler's code is not reused. Its lessons are.
- **It does not speed up work on the compiler.** 769 of the 841
  commits since Nov 25 that change behaviour change the compiler
  (91%). Each one changes the compiler's identity, so every record
  misses. What speeds up compiler work is in the process:
  - the sources are parsed again for each program: 18.7% of the busy
    time of the quick run;
  - `examples/tagged.lus` alone takes 23.7 s of the run's 36 s;
  - the deciders spend half their time reading atoms (E2).
- **It is not simple, though the store is.** The store is built. The
  compiler side is three moves of about 700, 250 and 400 lines. The
  block records of this repository were built on Nov 27 and removed on
  Nov 28.
- **E1 does not reach the cache at the grains proposed.** A budget is
  spent on one definition at a time, and a definition lies whole in one
  block. A hit keeps the outcome of each budget of its check, under the
  limits in its key. So nothing is charged, and warm equals cold. E1
  forbids every grain finer than a definition, until a count is a
  function of its question alone.

## What exists today

### `luminus_cache` (read: every file of the crate)

It decides the store and nothing of the compiler (its `CLAUDE.md`).

- **Keys.** A `Key` is made only by hashing, with BLAKE3 `derive_key`
  and the context "luminus 2026-11-27 cache key" (`key.rs`). A `Value`
  carries its content digest, with context "... cache value".
- **The file.** It is one file, `store-{FORMAT}.sqlite`, in WAL mode,
  with `application_id` "LMNC" and FORMAT 1 (`store.rs`). Its table is
  `value(key, content, cost, hits, worth, bytes)`. It has a unique
  index on `(key, content)`, an index on `worth`, and a `clock` table.
- **Reads.** A read checks both the digest and the key. A failed read
  is a miss of one of three kinds: Absent, Damaged or Unreadable.
- **Writes.** A write is one IMMEDIATE transaction. It evicts by least
  worth until the used pages are under the limit. A dropped write is
  Larger, Crowded or Unwritable. A key holds at most 8 values; the
  first whose reads verify is used.
- **Settings.** `busy_timeout` is 2000 ms and `synchronous` is NORMAL.
  Connections come from a pool. Hits are written at the next write.
- **`worth.rs`** is GDSF: worth = clock + hits·cost·2¹⁶/bytes. Its only
  use is the order of eviction. `Steps` (`key.rs`) is "what a hit on
  it saves", a measure for eviction. It charges no budget (E1, below).
- **Tests.** They cover:
  - a crash inside a write;
  - a torn log;
  - a full disk;
  - another format;
  - threads and processes sharing one store;
  - the limit;
  - a read among many values costs what it costs among few.

  I ran them: `cargo test -p luminus_cache`, 18 passed in 1.12 s.

It fits. Every record of this design is one key and one value. No
change to the crate is needed for the first move.

### The base of the test runner (read: `luminus_cli/src/check.rs`, `tests/runner/mod.rs`)

`Base` is already a cache, inside one process. It keeps each module of
a root by its text and by the modules each of its paths reaches
(`Kept::is`). It compares those modules by pointer. A later run whose
file is the same stands on the blocks that module's check admitted. So
the library is checked once per process for each set of limits. Its
comment names Lean's `.olean` as the model. The run prints its costs:

```
costs: 13 checks of 13 modules of the library, under 1 sets of limits
costs: 890 pieces of work, 119 s on every thread, by kind:
     118 s    889 pieces, the longest  23.7 s: as written
       2 s      1 pieces, the longest   1.6 s: the bases of the library
costs: the costliest pieces:
    23.7 s  examples/tagged.lus, as written
    13.9 s  library/stream.lus, as written
     8.1 s  constants/key_copy_of_a_library_call.lus, as written
     ...
programs: 889 programs, 0 failed, 0 owed
       36.05 real        96.88 user
       1423171252569  instructions retired
          2464993000  peak memory footprint
```

That is the quick run (`tunings=none`, 4 threads). What `Kept::is`
needs, each run still parses: every file it reaches, the library
included, is read and reduced again (`sources.reduced(file)`). In a
profile of the run (`sample`, 59,771 busy samples):

| Where | Share of busy samples |
|---|---|
| Checking blocks | 78% |
| Proof search (`driver::searching`) | 63% |
| Decided arithmetic | 44% |
| Reading and parsing sources (`luminus_abstract_syntax`) | 18.7% |

Inside decided arithmetic:

| Part | Share of the arithmetic |
|---|---|
| Reading atoms (`of_atoms`) | 50% |
| Conversion | 46% |
| Writing and typing the closed goal (`closed_goal`) | 35% |
| The simplex search (`luminus_decision_procedures`) | 5.7% |

### The block records of this repository (read: `git show 0aabaff44 7c70f3a38 8e8d37992`, and `scratchpad/kernel-shape/block-records.md` at `63f3d19f3^`)

They were built on Nov 27 and removed on Nov 28. How they worked:

- A record of a block was read before the block was elaborated.
- The record was shown to the kernel, which admitted it by a second
  walk.
- The key held the tuning. The compiler's identity was the hash of the
  executable.
- Reads of other blocks were noted for the key.

What their notes measured:

- **Failed blocks.** They had no record: on a warm base, 40 of 67
  blocks and 874,895 of 977,292 steps.
- **Savings.** Before a commit they saved 1.8 M of 230.9 M steps. The
  closing run saved 904 M of 3,437 M.
- **Partings.** Two checks of one block disagreed, for two causes: an
  owner of a shape read through the program, and paths of levels in
  the bytes.
- **Cost of noting reads.** It was 0.85 G of 22 G on the base. One
  check noted 8.31 M reads of 66,034 parts.
- **Values per key.** 33,716 of 249,373 writes were dropped as
  Crowded, past 8 values a key. On one key, that is a sign the bytes
  were not deterministic.
- **Size.** 31,600 records took 123 MB, 5.4 KB on average.

They went with the kernel's second walk (8e8d37992: "one check of a
block, no walk again and no records"). Today nothing could check a
record. A hit is trusted as the binary is (Trust).

### The old compiler's cache (read: `/Users/me/dev/luminus/docs/scratchpad/cache/` README, design, ceiling, prototype, contracts; `docs/compiler.md` §3.10; its git log)

**What it did.** One SQLite file per compiler identity, the BLAKE3 of
the compiler's sources. It kept records of blocks keyed by a Merkle
identity salted by the qualified name, kernel verdicts by identity,
and whole checks. Hits were trusted as the binary is.

**What it measured.** Its ceiling, read off its history at one
compiler:

- an edit of a body with an early cutoff keeps 0.98 of a run;
- real commits were covered at 0.90 to 0.997;
- the holes of statements elaborated again had all been seen before.

Its prototype timed whole runs:

| Run | Time |
|---|---|
| No cache | 28.8 s |
| First check, writing the store | 36.0 s (+25%) |
| Warm | 0.01 s |
| Whole check left out | 1.0 s |
| A rename | 2.2 s |

**Against the seven aims:**

1. **One store per machine.** Right, and kept here.
2. **A server.** Never built.
3. **Same shape, any names.** Hashes without binder names took a
   parameter rename from 630 G to 26.6 G (`996563df8`). Declarations
   stayed nominal by the qualified-name salt. Both are right, and both
   are taken here.
4. **Fine grain.** Tried three times and removed each time:
   - kept decisions of holes cost more than deciding again: 635 G
     against 571 G, and 606 G against 603 G (`352334608`);
   - records of goals were turned off because levels differed
     (`fa5bc269e`);
   - records of statements, slots and reads were deleted for blocks
     (`aa6b08990`).
5. **Cutoff.** A Merkle identity with an early cutoff, verdicts with no
   traced reads (`f8fa6db80`). Right, and taken here.
6. **SQLite.** Right.
7. **Speed.** The warm numbers are right. The 25% cost of the first
   check is a warning, for a compiler whose identity changes at most
   commits.

It is not reused as code. Its terms, crates and format are not this
compiler's, and this repository has its own store. Its lessons are the
design below: whole checks, Merkle with a cut, nominal salt, no fine
grain.

## The seven aims, answered

1. **One cache for the machine.** Yes. It is one SQLite file per user,
   shared by every worktree and every process (The store). Measured
   with `sqlite_processes.py`, on the store's own access pattern:

   | Processes | Point read | Transaction of 20 values of 5.4 KB |
   |---|---|---|
   | 1 | 8 µs | 1.0 ms |
   | 4 | 38 µs | 2.5 ms |
   | 8 | 166 µs | 5.8 ms |

   The last column includes the wait for the one writer. A run reads
   about 900 module records, so that wait is nothing next to a check.
2. **A server later.** Possible without redoing anything, if four
   things hold now (point 6 of the design).
3. **Same shape, any names.** Only where no reader reads the name, and
   it does not pay inside one run:
   - 24% of blocks have a shape met before in the run, but they cost
     0.9% of check time;
   - declarations are nominal, so a declaration's identity carries its
     qualified name;
   - the names of a type are read by named arguments and fields, and
     messages print them, so they stay in the interface.

   Within a closed question, de Bruijn indices already make the hash
   blind to bound names. Maziarz et al. is for open subterms, which no
   key here needs.
4. **Fine grain inside functions.** Not worth building:
   - 44% of decided goals repeat by shape, but the search is 5.7% of
     the arithmetic;
   - a goal's key needs the reading and the conversion that make up
     the rest;
   - the old compiler measured that keeping holes cost more than
     deciding them;
   - B2, B9, F6 and G3 make an answer finer than a whole check follow
     the order of the work.

   Repeats inside one run are a memo of the process, not of the store.
5. **A proof changes, the proposition holds.** Yes. This is the
   interface cut of move 2, and it is what the language promises.
6. **SQLite, simple and minimal.** Yes. It is already built.
7. **Faster compiler work, and simple.** No to both, with the numbers
   of point 7 of the design. It speeds up the work on the library and
   the tests, and parallel sessions at one commit.

## 1. The unit

The unit is a whole check: of a module (move 1), then of a block
(move 3). The probe (`probe.patch`, `repeats.py`, `edits.py`) gives:

| Edit | Redone, module grain | Redone, block grain |
|---|---|---|
| A library lemma's proof, no cut | 57.0 s (64%), median 100% | 3.57 s (4.0%), p90 17% |
| A library lemma's proof, cut at its statement | 1.81 s (2.0%), p90 5% | 0.01 s (0.0%) |
| The body of a library definition that is no proof | 71.9 s (80%), median 100% | 7.49 s (8.4%), median 0.21 s, p90 35% |
| One test file | 0.06 s, median 2 ms | the same |

The cost of the run's checks was 89.6 s over 9,090 blocks (the probe's
per-block times). The table counts 656 lemma blocks and 731 definition
blocks of the library.

The 14 modules that every run loads (the modules of roles, and
`logical`) are reached by almost everything. So at module grain, an
edit of any of them redoes 62% to 100%.

Why not finer than a block: the repeats are cheap, and a finer answer
follows the order of the work (B2, B9, F6, G3, below). Why not only
modules: the cost would follow the module around an edit, not the
edit. Move 3 is worth building if library work keeps the edit-check
loop on modules of the base.

## 2. The key

```
module key = BLAKE3("luminus … module", compiler, limits, target,
                    the file's text, the module's qualified name,
                    the identity of each module it reaches, in the file's order)
block key  = BLAKE3("luminus … block", compiler, limits, target,
                    the block's statements, each at its place among them,
                    the module's qualified name,
                    the identity of each block it reaches)
```

- **The compiler.** BLAKE3 of the sources of the crates the check
  links, `Cargo.lock`, `rustc -vV` and the host triple. A build script
  makes it. Not the executable's hash, which the removed records used:
  the test binary and `luminus` are two executables that run one check,
  and should share. The crate hashes in symbols are the same across
  three worktrees (`nm`: `CsbZGCBr16ruR_13luminus_terms` in all three),
  so a hash of the sources loses nothing that the binary would catch.
  The host triple is there because the budget `stack` counts bytes of
  frames.
- **The limits.** `Limits` whole, the tuning with it. The tuning should
  move no answer (`run.rs`: "it is no bound"). E1 shows it moves the
  count of `steps` today, so it stays in the key until E1 is fixed. A
  `budget(n)` is in the text.
- **The target.** Whatever of the target the check reads. If that is
  only the module `std.target`, its identity carries it already.
- **The text.** Exact bytes. A change of layout misses one module (or
  one block), but its interface is the same, so nothing that reads it
  misses. Messages are then right to the byte: positions and names
  both come from the text in the key.
- **The identity of what is reached.**
  - In move 1 it is the module's key: a plain Merkle tree, computed
    from texts alone before any check.
  - From move 2 it is the hash of the interface: the qualified name;
    each member's name, type and the facts its block states (acts,
    termination, holds, levels); and the body of each member that may
    unfold.
  - A lemma, an action and a definition that may not end give no body.
    `theory.md`, Lemmas: "A call of it never unfolds: what uses it
    depends on its type alone."
  - Mentions inside an interface are by identity, so the cut is
    transitive.
- **Not in the key:**
  - a path of the machine;
  - an address (the checkers' pointers are reused across blocks, as
    the probe found);
  - a thread count;
  - the order modules were checked in;
  - the time;
  - the state of the store.

**An error after a hit.** At module grain the record keeps the run's
`Found`, its messages. Every position and name in it comes from the key
or from a reached interface. If a message points into an imported file,
the interface carries those sites too. Move 2's test compares the
`Found` of a hit with a cold check. At block grain, positions are kept
relative to the block's first byte, and moved by one add when the block
is read back. The removed records failed on exactly this: file
statement numbers kept in a record (0aabaff44, "Fix").

## 3. What a change drops

At module grain, an edit drops:

- the edited module;
- every module whose key reaches it through an interface that changed.

What is opaque, by the text: a lemma (its type alone), an action, a
definition that may not end, and an `unfolds_only_when_closed` one
applied to open arguments.

What unfolds: every other definition's body. An edit of it drops all
that reach it, transitively.

The levels a proof names are its own, like Rocq's `PrivateMonomorphic`
universes (read: `opaqueproof.mli`). So they stay out of the interface.
The removed records parted on level paths in the bytes; move 2's test
must show that the interface does not carry them.

## 4. Trust

- **A hit never changes an answer.** The key holds everything a whole
  check reads. Two runs with one key then give one answer, if the
  check is deterministic. Each move proves that with a test of its own:
  - every program of the quick run is checked cold, then warm;
  - the `Found` and the bytes must be equal;
  - the bytes must be equal with 1 and 4 threads;
  - a switch of the run checks behind every hit and says LUS9003 where
    the two part, as the removed `parting` did.

  That switch is a test's, not a user's. rustc checks its fingerprints
  in the same way (`-Z incremental-verify-ich`, recalled).
- **No budget enters an answer.** See E1. A record keeps whatever its
  check said under the limits in its key. No hit crosses limits or
  tunings.
- **The tests that compare tunings use no store.** `tunings=all` and
  `pairs=all` exist to compare checks; a hit would hide what they test.
  Only the run as written reads and writes the store.
- **The reader's checks are cheap.**
  - the digest of each value is checked (`luminus_cache`);
  - the header of the bytes is checked (`FORMAT` of `bytes.rs`, 18);
  - the key the value claims is checked.

  Nothing checks a block's content: no kernel exists. A block read back
  is admitted by one function of `luminus_rules` that only the cache
  calls (`compiler/CLAUDE.md`: only the rules make `Admitted`). Lean's
  `.olean` and Rocq's `.vo` are likewise loaded unchecked; `lean4checker`
  and `coqchk` are separate tools (recalled).
- **A corrupt file is a miss.** The crate tests a torn log, a crash and
  bytes changed on the disk. A file SQLite cannot open closes the store
  for the run. The run then checks everything and says so.
- **Two compiler versions** have two identities, so they never share a
  record. The format of the store is in the file's name.
- **An untrusted server writer.** Later (point 6).

## 5. The store

- **Schema.** `luminus_cache` as it is: `value(key, content, cost, hits,
  worth, bytes)` and `clock`.
  - A module's value holds a header, the interface identity, the
    `Found`, and `to_bytes` of each block (FORMAT 18).
  - A block's value holds its bytes and its relative sites.
  - `cost` is the steps the check took, for eviction alone.
- **One value a key.** The check is deterministic, so a second value
  under one key is a defect. The run prints it as a finding. The 8 of
  the crate stay as room. They are not a feature.
- **The byte limit.** One run of the quick run writes about 9,090
  blocks × 5.4 KB ≈ 49 MB. The compiler's identity changes about 60
  times a day (769 commits in 13 days). A default of 2 GB holds about
  40 identities, about one day of sessions. GDSF drops an identity no
  one asks for first, since its worth stops at the clock of its last
  hit.
- **Where it lives.**
  - `~/Library/Caches/luminus/store-1.sqlite` on macOS;
  - `$XDG_CACHE_HOME/luminus/` elsewhere;
  - `LUMINUS_STORE` names another folder, or `none`.

  Never on a network file system: SQLite's WAL needs memory shared on
  one host (read: sqlite.org/wal.html).
- **Writes.** One transaction per module, short. Long readers starve
  the checkpoint (wal.html). A read of the crate is one
  statement, read whole, and holds nothing after it.
- **Not a directory of files, not LMDB** (recalled).
  - A directory, as ccache, sccache and Bazel's disk cache use, needs
    its own scan to evict and its own atomic renames.
  - LMDB also has one writer, a fixed map size, and is one more
    library.
  - SQLite is settled, and the crate is tested.

## 6. What a server needs now

Four things, each true of this design:

1. **Keys are content and portable.** No path, address or time. The
   compiler's identity comes from the sources and the toolchain.
2. **Values check themselves.** Their digests do (built).
3. **A value is self-contained bytes.** `from_bytes` needs nothing of
   the machine.
4. **The map from a key to a digest is the trusted part.**
   - Content behind a digest can come from anyone.
   - A key→digest claim says "this compiler said this of that". Nix
     calls these realisations and requires them signed (read: Nix RFC
     62).
   - Bazel lets only CI write its remote cache; clients only read
     (read: bazel.build/remote/caching, `--remote_upload_local_results=false`).

The server is then a reader in front of the local store. On a miss it
asks the server. It checks the signature of the claim and the digest
of the content, then writes locally. Only CI signs, at commits of
`main`. Nothing of this is built now, and nothing above must change for
it.

## 7. What it buys

Today, the quick run: 36 s wall, 119 s on every thread, 1.42 T
instructions, 2.6 GB peak.

| After | Redone, from move 1 | Redone, from move 3 |
|---|---|---|
| Nothing | parse + about 900 lookups: est. 2–4 s wall | the same |
| One test | 0.06 s mean, median 2 ms | the same |
| One library lemma's proof | 64% (move 1); 1.81 s (2%) from move 2 | 0.01 s |
| One library function's body | 80%, median 100% | 7.49 s (8.4%), median 0.21 s |
| The compiler | 100%, plus writes: est. +3–5% | the same |

- **Nothing edited.** This includes a docs commit: 295 of 1,136
  commits change no source. The old compiler measured the same case
  at 1.0 s ("whole check left out"). The estimate is mine and must be
  measured by move 1.
- **The compiler.** 91% of the commits that change behaviour are this
  row. The write cost is estimated from about 900 transactions at 1–6
  ms each, and `to_bytes` of each block.

So the store pays where the compiler is fixed:

- the work on the library (12 commits) and on the tests (60);
- docs-only commits;
- the first run of each session at a `main` another session already
  checked.

It does not pay in the loop of editing the compiler and running a
folder, which is most of the work. For that loop, these pay more:

- parse each file once per process: up to 18.7% of busy time, every
  run;
- the cost of `tagged.lus`: 23.7 s, the run's longest piece;
- E2: a neutral opened again at each comparison;
- the reading of atoms: half of the arithmetic.

## 8. The moves

Before them, not of the cache:

**0. Parse once per process.** `Base` keeps a file's reduced syntax by
its text, so every run that reaches the file reads it once.
- Size: about 150 lines in `luminus_cli`.
- Ends at: `luminus_abstract_syntax` under 3% of busy samples. The
  instructions of the quick run drop by up to 18%, to be measured.

The moves of the cache, each whole and measured on its own:

**1. Module records.** Makes `Base` persistent, with `Kept` keyed by
content in place of pointers. A module taken from a record must be the
module its check makes: the `Module` its names are (`luminus_names`,
`Names::add` reads every field of a `CheckedBlock`), and the `Found` of
its file. So the record holds more than the blocks and the report.
- Parts:
  - the compiler's identity: a build script of `luminus_cli` over the
    path dependencies of `luminus_checker`, read from the manifests,
    and the files `check.rs` reaches by `crate::` paths, with
    `Cargo.lock`, `rustc -vV`, the target and the profile. So
    `luminus_backend`, `luminus_cache` and the command's other files are
    not in it. With a test of that list: about 150 lines;
  - the levels and the paths they name, in a block's bytes, which
    write neither today (`bytes.rs`, FORMAT 19): about 120 lines;
  - the blocks of a module in the order of its file, each import as a
    module, a place there and a member: about 100 lines;
  - what `Names::add` reads beside a block: the exports and what an
    alias stands for, the constructors, the roles and those read, the
    instances and their slots (keyed by block addresses today), the
    instances that failed, the symbols with their C prototypes, the
    operations of numbers, the places, what was not checked: about
    350 lines;
  - the rules its lemmas state (`Stood`: an `Arc<Rule>` of terms, keys
    and written positions, and an order of assignments), written, or
    made again by `rule_stands`: about 150 lines;
  - the blocks of shapes a check sets apart (`CheckedBlock::shapes`),
    read back into the one table of shapes of the run: about 120 lines;
  - the `Found` of the file: diagnostics with notes, edits and
    sections, each template a `&'static str` read from a table of the
    templates, and the blocks that failed, keyed by addresses today:
    about 250 lines;
  - an `Admitted` for a block read back, one function of
    `luminus_rules`, and the set of blocks a run stands on: about 80
    lines;
  - the key, the reads and writes in `Base`, a store under
    `compiler/target/` for the tests, none for the runs that compare
    tunings, and the costs printed: about 250 lines;
  - the tests of Trust: cold equals warm over the quick run, 1 thread
    equals 4 (`twice` with the store), the switch that checks behind
    every hit: about 150 lines.
- Size: about 1,700 lines in all. The first count, 700, took a record
  to be the blocks and the report.
- Ends at: a quick run with nothing edited checks 0 modules. The rows
  "nothing" and "one test" of point 7.
- Smaller, about 650 lines: a record of a program's report alone, its
  diagnostics and what it could not check, keyed by the Merkle of the
  run's files. A quick run with nothing edited then checks 0 modules,
  and an edit of one test checks that test and the library once in the
  process. It gives no blocks, so a program that must be lowered (the
  backend's tests) is checked as today. Move 2 still applies: a module
  checked writes its interface identity beside it.

**2. Interfaces and the cut.** The identity of a module becomes its
interface hash.
- Size: about 250 lines in `luminus_terms`, with a test that an edit
  of a proof keeps it and an edit of a type does not.
- Ends at: an edit of a library lemma's proof redoes 1.81 s mean (2%),
  against 64%.

**3. Block records inside a module.** Taken up only if library work
needs it.
- Size: about 400 lines.
- What it needs:
  - each block's bytes deterministic: the two partings of the removed
    records, and statement places relative to the block;
  - the check of a block reading nothing of its module but the blocks
    beneath it.
- Ends at: a lemma's proof redoes 0.01 s; a body redoes 7.49 s mean.

**Not worth building:**

- keys by shape across declarations (0.9% of check time);
- records of the deciders' goals, or of holes, inside a definition
  (above, and the old compiler's 635 G against 571 G);
- noted reads in place of interfaces: 3.9% of a check (0.85 G of 22 G)
  for a cut the text already gives;
- erasing local binder names from interfaces, until messages never
  print an unfolded body;
- a server, now;
- another store.

## The audit's entries (`scratchpad/specification/failing.md`, 0d6e0ffa2)

**E1, first.** A budget is spent on one definition at a time
(`run.rs`, `Limits`: "spent on one definition at a time"). A definition
lies whole in one block, and a block in one module. A record is a whole
check, so it keeps the outcome of each budget of that check under the
limits in its key, LUS9002 included.

So a hit charges nothing. No budget spans two checks, so no step it
saves was owed to a count. Warm and cold give the same answer under
one key, and the Trust test checks it. `worth.rs` is not a charge:
`Steps` only orders eviction, and must not become one.

What `lanes.lus` and `tagged.lus` show is that the count of a question
today follows the shortcuts. They fail with LUS9002 under the plain
tuning and pass under every other. So the tuning is in the key.

A record finer than a definition would need its count charged on a
hit, and that count would have to be a function of its question alone.
It is not, by E1 and E2. That is the second reason nothing finer is
proposed. Once E1 is fixed, the tuning can leave the key, but the runs
that compare tunings still read no store.

**B2, B9, F6, G3.**

- **What a kept answer may read:** its key alone. That is the text of
  its module or block, what that reaches (frozen, by identity), the
  compiler, the limits and the target.
- **What it may not read:**
  - when an unknown was solved, relative to anything outside the check;
  - which other checks ran before it in the process;
  - a memo that outlives a check, if its answer or its counted cost
    depends on what filled it;
  - an address, a thread, a time.

All four entries are orders inside one check:

- B2: when `S` is solved;
- B9: a term with two values, by when it was evaluated;
- F6: the order of the path index;
- G3: 50 readers that may say "no" of an unknown.

A whole check runs them in the one order it always runs, so a record of
it is as deterministic as the check. A cache does not move them. They
are why no record is finer than a check: a goal's answer kept from one
order and read in another would be the change B2 describes. B9 also
breaks "one term, one value", which every key by shape needs.

**E4.** The key of a copy is the question of a key by shape:
- close the values over a binder for each variable they read, in the
  order met;
- intern that, so one shape is one term;
- for closed terms in de Bruijn form, equal shape is then equal term
  (Maziarz et al., pp. 1–3).

It is a memo inside one check, and it belongs in `copies.rs` as the
audit says. It is not a record of the store: the walks it saves are
inside a block's check. The same function would serve a finer key, if
one is ever wanted.

**B13.** The budget `stack` decides `by_call` where `bound` passes. The
stack's count is the frames' bytes, set by the compiler and the tuning,
and both are in the key. A record of it says LUS9002 again under the
same key, and is right to, since a larger budget may still accept it
(errors.md, Limits). Records keep failed checks with their `Found`,
since the key holds the whole text. So the tests that expect errors
hit too.

**E5.** What the store holds outside a run is bounded by its byte
limit, and the crate tests the limit. A block read back is a frozen
`Block`, held as an import is held today, outside any region of a
check. So it never counts toward `space` and never grows one. The
region's growth outside a run of the machine is untouched by the cache.
The audit's fix, a count of the bytes made since the definition began,
is a count no tuning moves. That is the property E1 needs of `steps`.

## Sources

**Read:**

| Source | What |
|---|---|
| This repository | `luminus_cache`; `luminus_cli/src/check.rs`, `tests/runner/mod.rs`; `luminus_terms` (`share.rs`, `store.rs`, `declaration.rs`, `form.rs`, `block.rs`, `bytes.rs`); `luminus_checker_theories/src/decided.rs`; `luminus_rules_block_in_work/src/run.rs`; `luminus_values/src/limits.rs`; `language/theory.md` (Lemmas), `errors.md` (Limits), `syntax.md` (`budget`); the commits named above; `scratchpad/specification/failing.md` |
| The old compiler | `docs/scratchpad/cache/`, `docs/compiler.md` §3.10, its git log |
| Lean 4 | `Expr.lean` (the hash ignores binder names); `expr_eq_fn.cpp` (equality up to alpha) |
| salsa | `durability.rs`; `backdate.rs` (backdating, with a caveat for cycles) |
| rustc | dev guide, incremental (red-green, fingerprints); `rustc_incremental` `file_format.rs` (the cache is dropped on any change of version); `--keep-stage-std` (an unsound reuse of std, by design) |
| GHC | `Iface/Recomp.hs`: fingerprints of names, Note [Fingerprinting recursive groups], #18733 (hash a recursive group by position) |
| Agda | `Imports.hs` (source hash and full hash); `Serialise.hs` (a version bumped by hand) |
| Rocq | `coqc.ml` (`-vos`, `-vok`); `opaqueproof.mli`; `clib/hashcons.mli`; `constr.mli` |
| Isabelle | `Build/store.scala`: SHA1 of sources and heaps, SQLite and PostgreSQL build databases |
| Dafny | `BoogieGenerator.cs`: checksums under VerifySnapshots |
| Verus | `query.rs`: caches inside the process only |
| Maziarz et al., PLDI 2021 | pp. 1–3 |
| SQLite | wal.html |
| Bazel | remote caching (AC and CAS, CI-only writers, poisoning) |
| Nix | RFC 62 (realisations signed, content addresses not) |
| F\* | hints (unsat cores, a fallback without the hint, `--use_hint_hashes`) |
| Unison | "the big idea" (the hash of the tree, names as metadata) |
| Why3 | sessions: a search summary of the VSTTE 2013 paper, §3.1. The HAL page refused the fetch; the PDF was not opened. |
| Reference notes | `papers/hashing-modulo-alpha.md`, `build-systems-a-la-carte.md`, `leino-wuestholz-fine-grained-caching.md`, `notes/08` §2.6 |

**Recalled:**

- Filliâtre and Conchon 2006; Ershov;
- ccache's direct mode; sccache; git's object store; LMDB;
- Lean's Lake, `.olean` and `lean4checker`; `coqchk`; rustc's
  `-Z incremental-verify-ich`;
- Shake; Adapton; rust-analyzer's durability; Rocq's caveat for
  `-vos` with sections.

## Prototypes, and what was installed

Nothing was installed. Every tool used came with the machine: Python 3
and its `sqlite3`, `sample`, `nm`, `/usr/bin/time`.

| File | What it does | How to run it |
|---|---|---|
| `probe.patch` | Hashes each block and member by shape, skipping name words, with mentions by identity. Writes `block`, `edge`, `member` and `decided` lines with each block's check time. Also times each ask of the arithmetic. | `git apply`, then set `LUMINUS_PROBE` (and `LUMINUS_PROBE_ASKS`) to a file, run the programs, and `git apply -R`. |
| `repeats.py` | Counts the repeats by shape in a probe file. | `python3 -I repeats.py PROBE` |
| `edits.py` | The table of point 1, at block and at module grain. | `python3 -I edits.py PROBE` |
| `profile.py` | Shares of busy samples, by crate and function, from macOS `sample`. `ROOT` keeps only what is under one function. | `python3 -I profile.py SAMPLE` |
| `sqlite_processes.py` | The table of aim 1. | `python3 -I sqlite_processes.py FOLDER`; remove the folder after. |

`runs/` keeps the quick run's output and the two profiles. The probe's
data, the sample (516 MB) and the asks were removed: the scripts make
them again.

Outside the worktree, `reference/fetch.sh` of the main checkout now
widens two sparse clones: `compiler/GHC/Iface` and `Unit/Module` of ghc,
and `src/Pure/Build` of isabelle. The research skill asks for this.

The counts of block times are times, used only as shares within one
run. No per-block count of instructions exists. The probe's identity
merges equal shapes across declarations, which the design keys apart.
So its dependents are a bound from above.
