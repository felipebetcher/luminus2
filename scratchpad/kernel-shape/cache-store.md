# The store of stage 2, for the piece that writes records

`luminus_cache` is on `feat/cache-store`. It keeps bytes under a key, and
nothing of the compiler is in it. This file says what the piece that
writes block records must know to use it. Delete it when stage 2 closes.

## Using it

- `Store::open(folder, limit_in_bytes)`. The run gives the folder. Treat
  `Err(Closed)` as a run with no store, and report it if you want to.
  The file is `store-<FORMAT>.sqlite`, so a store with another schema is
  never opened.
- Put the format of the record in the key. The store versions only its
  own schema. If the encoding of a record changes, hash the new version
  into every key so that old records are never found. The store
  verifies that the bytes are the bytes that were written. It does not
  verify that they decode.
- `read(&key)` gives `Found` (at least one value, the most worth first)
  or `Missed(Miss)`. Verify the reads of each value in order and take
  the first that holds. Then call `hit(&value)` on it: this makes it
  worth more and is written at the next write.
- `write(&key, bytes, Steps)` takes the cost in the steps the run
  counted to make the record. It does not take time. A write may be
  dropped, which is a miss on the next run and nothing more.
- A key holds at most 8 values (`VALUES_PER_KEY`). A key whose reads
  change often churns through them, and the least worth goes first.
- `Store` is `Sync`. Share one through an `Arc` or a reference across
  the threads of a run. Each operation takes a connection from a pool.

## Still open

- Files of older formats (`store-<n>.sqlite` with another `n`) are never
  removed. Removing one safely needs to know that no other run still has
  it open, since deleting an open SQLite file is undefined
  (sqlite.org/howtocorrupt.html, 2.5).
- The limit bounds the pages in use. The WAL beside the file is
  SQLite's, and it grows past a thousand pages only while a reader holds
  an old snapshot.
- A read's cost in pages is the depth of the B-tree, a log of the
  values held to a base of about a hundred. The steps of SQLite's
  machine for one read are the same among 16 values and among 4000, and
  no statement scans. The tests count that. A truly constant read
  would need a hash table on the disk, and the directory of a file
  system, as git and ccache use it, is itself a B-tree.
- Measure the record's size once records exist. SQLite measured small
  blobs (around 10 KB) as faster in the database than in files, and
  blobs under about 100 KB as faster inline.
