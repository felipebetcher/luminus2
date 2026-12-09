# The table

Instructions retired by each program here and by its C, built as
`CLAUDE.md` says, on arm64-apple. A row is measured again when a change
reaches what its program runs. Each count holds the start of a process,
about 10.5 million instructions of the loader, in both columns.

| Program | Here | C | Here over C |
|---|---:|---:|---:|
| `found`: ten million searches of `binary_search.lus` | 399,228,059 | 409,593,783 | 0.97 |
| `address`: a cell's address read each turn of a loop that writes it | 100,939,984 | 100,886,864 | 1.00 |
| `relaxed`: ten million relaxed loads of a cell that escapes | 51,035,492 | 50,903,148 | 1.00 |
| `scan`: 1,000 counts of one byte over 1 MiB | 2,213,544,099 | 2,213,524,917 | 1.00 |
| `search`: ten million lower bounds in 65,536 words | 1,401,855,478 | 1,401,718,430 | 1.00 |
| `first`: 200,000 linear searches in 4,096 words | 2,476,195,407 | 2,476,238,037 | 1.00 |
| `kinds`: the price of 65,536 parcels by class, 2,000 times | 799,074,899 | 1,060,375,668 | 0.75 |
| `crc`: CRC-32 of 1 MiB through a table, 150 times | 1,277,218,514 | 1,276,737,533 | 1.00 |
| `sieve`: the primes below 2^21, 150 times | 1,942,092,982 | 1,941,740,165 | 1.00 |
| `sort`: heapsort of 65,536 words, 150 times | 2,998,226,872 | 2,992,157,951 | 1.00 |
| `windows`: 4,096 windows of 64 words, 2,000 times | 463,333,552 | 593,760,636 | 0.78 |
| `buckets`: 65,536 keys counted by a power of two, 2,000 times | 1,191,639,568 | 1,060,689,432 | 1.12 |
| `trees`: a tree of depth 16 made, walked and freed, 80 times | 3,887,601,953 | 3,923,899,781 | 0.99 |
| `chain`: a million pushes and pops, 15 times | 5,136,518,343 | 5,121,887,398 | 1.00 |

What each row found:

- `found`: the three-way `decide` of the order gave an `i8` the match
  switched on; the matched callee in place removed it.
- `address`: `address` is `ptrtoint`, as C's cast is, and the two loops
  are the same IR: LLVM hoists the `ptrtoint` out of the loop and keeps
  the cell in registers. The exposure costs nothing here.
- `scan`: 6,314,225,837 before the one end of a turn. Each arm of the
  `match` jumped to the head, two latches, so LLVM did not vectorize
  the count; every turn now meets in one block (`code_form.md`, 3,
  item 2).
- `relaxed`: the loop is `ldapr` here and `ldr` in C, four instructions
  a turn in both. The order of `ldapr` is not counted in instructions.
- `kinds`: 1,193,533,334 before. The match of the class switched on
  three numbers and sent the fourth by default, so LLVM allowed any
  other number and chose a comparison and a select. A match of every
  constructor of a tag now has no default, which is `unreachable`
  (`code_form.md`, 3, The facts), and LLVM reads the price from a table
  of four. C's `switch` on an enum keeps a default: its enum holds any
  number of its type.

- `windows`: an offset and an index add up below the count, so their
  sum is `add nuw` and LLVM vectorizes the window. In C the sum of two
  `uint32_t` may wrap, and the vector loop stands behind a test.
- `buckets`: the remainder by a width the proofs say is a power of two
  is `udiv` and `msub` here, where C writes the mask, `and`. LLVM learns
  a power of two from `llvm.assume(ctpop(x) == 1)`, and the copies keep
  no fact of a field but the range of its niche (`compilation.md`,
  Layout), which says nothing of a power of two, and a tuple type keeps
  none. What the copies may keep of a field is a rule of the text.
- `chain`: 5,194,577,755 before. `push` gives its `Result` in a
  record, which the program binds and then matches; the two returns of
  `push` met in one phi of `{i8, ptr, i64}` that LLVM neither split nor
  threaded, three instructions a push. The matched callee in place now
  reads the switch on a call's result in the form after erasure, so a
  field bound to a name is the call's result, and each return of `push`
  jumps to its arm. The pop counts down where C tests the pointer, as
  the program is written: one instruction a pop.

Not measured: `prefix`, `copy`, `jump`, `matmul`, `scatter` and
`fannkuch` write two blocks in one loop, and a loop whose invariants
hold two tokens is refused at its entry (`failing.md`, B23).
