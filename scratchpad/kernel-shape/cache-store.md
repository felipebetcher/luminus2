# The store of stage 2: what is open

`luminus_cache` keeps bytes under a key, and a run of `luminus_cli`
reads and writes it (`records.rs`). How to use it is in its
`CLAUDE.md` and at the top of `store.rs`. Delete this file when stage 2
closes.

## Open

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
- A record of the base is 5.4 KB on average (5.99 MB for 1,108
  records), inside what SQLite measured as faster in the database than
  in files (around 10 KB) and as faster inline (under about 100 KB).
