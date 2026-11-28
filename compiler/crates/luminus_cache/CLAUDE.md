# The cache

What a run may keep for the next: bytes under the hash of a question,
on the disk. No crate of the compiler uses it yet. It knows nothing of
the compiler, of a block or of a read:
whoever writes a value says what it cost, and whoever reads one checks
that it still holds. Many values may sit under one key, and the first
whose reads verify is the one used.

- `key`: `Key`, the BLAKE3 hash of a question, made only by hashing
  (`Key::of`, `Key::hasher`); `Value`, the bytes kept under a key, made
  only by a read that checked them against their digest, with what its
  writer said it cost; `Steps`, what a value cost to make.
- `store`: `Store`, one SQLite database in WAL mode in a folder its
  caller gives. `read` gives the values of a key, the most worth first,
  or a `Miss` that says why there are none. `write` keeps bytes under a
  key and says in `Written` whether they were kept or why they were
  dropped. `hit` says that a value was used, which makes it worth more.
  `open` refuses with `Closed` a folder it cannot reach and a file that
  is not a store of its format. The top of the module says how each
  way to go wrong is caught, and the cost of each operation.
- `worth`: which value goes first when the store is full,
  Greedy-Dual-Size-Frequency over the steps saved per byte held.

Nothing here can give bytes that were not written. A failure of the disk
is a miss or a write that was not done, never an error for the check
that asked. The limit and the worth only decide what is let go, and
whatever is let go is done again by whoever needs it.

The tests are in `tests.rs`, one for each way to go wrong and one for
each bound on cost that can be counted. A test that needs a crash or
several processes runs this test binary again as a child process.

It depends on BLAKE3 and on SQLite, through `rusqlite` with SQLite built
in, and on no crate of the compiler.
