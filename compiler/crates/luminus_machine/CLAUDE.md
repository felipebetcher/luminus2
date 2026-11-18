# The machine

The engine that runs rules: any listing of `luminus_rules`, with no
feature known to it. It is `scratchpad/proof/Machine.v` in Rust, one
definition for one function; each module names the section of Machine.v
it is, and says where it replaces a scan of the machine by a structure
(`scratchpad/proof/machine/ALGORITHM.md`).

- A **task** is a rule running, with the frames it returns to. Asking a
  question runs the question's rule in the same task, on a frame above
  the asker's (`task.rs`). Each rule's frames are kept in a table of its
  own coroutine type (`luminus_rules`, `listing.rs`), so a frame is held
  at its size and nothing is boxed.
- A **space** (Machine.v's group) is a part of the run with its own layer
  of the store: the root, a block's, a block's try, an attempt's, a
  trial's or a round's (`spaces.rs`). A space commits into the one
  around it or fails (`ending.rs`).
- A space takes a step of its own only where nothing inside it can move
  (`choosing.rs`): it opens a trial for its least choice, restarts a
  round from what it answered, or refuses what is stuck, logging what
  each task waited on.
- A trial gives its frame back by a trail (`trail.rs`), and the memory
  takes an answer again where what its run read still holds
  (`memory.rs`).
- Names: places, scopes, keys and cells as Design.v makes them
  (`names.rs`).

A task that can step is on a queue; one that cannot waits on the fact it
read, and a tell of that fact wakes it. `Machine::audit` checks every
structure kept in step against the scan it replaces; the tests run it
after every step.

## How it is checked

`tests/corpus.rs` runs the programs of `tests/corpus/quick.txt` and
compares each ending with Machine.v's: the verdict, the facts owned in
Root, and the failures logged. The file is written by
`scratchpad/proof/machine/dump.sh` from the search's quick check, and
holds only systems whose every order ends alike on the machine, so a
difference is a fault of the Rust. The other tests are languages written
for one point each: the memory and attempts (`rules.rs`), patterns,
guards and contributions (`features.rs`), levels (`levels.rs`) and the
count of uses (`count.rs`).

`examples/tour.rs` is the engine in one page. `examples/speed/` measures
it against a checker written directly.
