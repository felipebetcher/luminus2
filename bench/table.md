# The table

Instructions retired by each program here and by its C, built as
`CLAUDE.md` says, on arm64-apple. A row is measured again when a change
reaches what its program runs. Each count holds the start of a process,
about 10.5 million instructions of the loader, in both columns.

| Program | Here | C | Here over C |
|---|---:|---:|---:|
| `found`: ten million searches of `binary_search.lus` | 399,029,760 | 409,082,024 | 0.98 |
| `address`: a cell's address read each turn of a loop that writes it | 100,943,849 | 100,703,367 | 1.00 |
| `relaxed`: ten million relaxed loads of a cell that escapes | 51,320,331 | 51,058,815 | 1.01 |
| `scan`: 1,000 counts of one byte over 1 MiB | 2,214,183,039 | 2,214,104,051 | 1.00 |
| `search`: ten million lower bounds in 65,536 words | 1,402,520,069 | 1,402,590,830 | 1.00 |
| `first`: 200,000 linear searches in 4,096 words | 2,476,383,252 | 2,477,447,407 | 1.00 |
| `kinds`: the price of 65,536 parcels by class, 2,000 times | 798,281,746 | 1,060,553,356 | 0.75 |
| `crc`: CRC-32 of 1 MiB through a table, 150 times | 1,277,961,984 | 1,277,720,856 | 1.00 |
| `sieve`: the primes below 2^21, 150 times | 1,940,986,400 | 1,943,401,270 | 1.00 |
| `sort`: heapsort of 65,536 words, 150 times | 2,998,132,772 | 2,991,436,796 | 1.00 |
| `windows`: 4,096 windows of 64 words, 2,000 times | 462,640,861 | 593,611,875 | 0.78 |
| `buckets`: 65,536 keys counted by a power of two, 2,000 times | 1,061,875,186 | 1,061,697,301 | 1.00 |
| `trees`: a tree of depth 16 made, walked and freed, 80 times | 3,887,722,296 | 3,923,963,166 | 0.99 |
| `chain`: a million pushes and pops, 15 times | 5,135,082,060 | 5,119,849,280 | 1.00 |
| `prefix`: running sums of 65,536 words into another block, 12,000 times | 4,731,809,359 | 4,732,107,038 | 1.00 |
| `copy`: a block of 65,536 words set, then copied over, 20,000 times | 2,962,719,603 | 2,962,858,966 | 1.00 |
| `jump`: pointer jumping over 65,536 nodes, 500 turns of two rounds | 570,345,684 | 570,296,463 | 1.00 |
| `matmul`: the product of two matrices of 128 by 128 words, 600 times | 3,873,952,394 | 3,873,221,926 | 1.00 |
| `scatter`: 65,536 words to their places by a table, 500 turns of two rounds | 504,073,952 | 504,168,033 | 1.00 |
| `fannkuch`: the flips of every permutation of 10 items | 1,005,934,515 | 1,002,898,926 | 1.00 |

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
- `buckets`: 1,191,639,568 before. The remainder by a width the proofs
  say is a power of two was `udiv` and `msub`, where C writes the mask.
  The proofs of a `Width` are assumed where `count_by` opens it
  (`facts.md`, 2), `llvm.assume(ctpop(size) == 1)` among them, and LLVM
  writes the mask.
- `chain`: 5,194,577,755 before. `push` gives its `Result` in a
  record, which the program binds and then matches; the two returns of
  `push` met in one phi of `{i8, ptr, i64}` that LLVM neither split nor
  threaded, three instructions a push. The matched callee in place now
  reads the switch on a call's result in the form after erasure, so a
  field bound to a name is the call's result, and each return of `push`
  jumps to its arm. The pop counts down where C tests the pointer, as
  the program is written: one instruction a pop.

The six below write two blocks in one loop. In both builds of each,
LLVM inlines every function into `main`, where each block is the result
of a `malloc`, which LLVM tells apart from any other: no loop of the
six stands behind a test of overlap, in either build. The halves of
`scatter` are one `malloc`, and there no build vectorizes the store at
a place read from a table. So these rows measure no `noalias`
(`scratchpad/backend/facts.md`, part 1): it would tell LLVM what the
inlining already told it.

- `prefix`: the running sum is a chain from one cell to the next, so
  neither build vectorizes it, and the two loops are the same. The sum
  is `add nuw` here, by the bound the loop carries.
- `copy`: the copy is `memcpy` in both, and the set a loop of vector
  stores in both.
- `jump`: each generation of weights and of successors is a block of
  its own, in both. As first written, two generations shared a block,
  each in a half; the halves of the block of successors, whose items
  hold a proof, cost the check their count (`failing.md`, E6). The C
  over halves retires 799,649,560: LLVM cannot tell the halves apart,
  where it tells four blocks apart. The reads at a successor are
  gathers, so the round is scalar, unrolled by two, in both.
- `matmul`: the inner loop is scalar, unrolled by four, in both: arm64
  has no vector multiply of 64-bit words. The count of a block is read
  from the inputs: written as a number, it costs the check its cells
  (`failing.md`, E6).
- `scatter`: the two halves of the block of words are slices, as in C.
  The store at a place read from the table keeps the round scalar in
  both.
- `fannkuch`: 3,035,589 more here, under one instruction a permutation
  of 3,628,800. The frame's arrays start as zeros here, two `memset`s,
  where C leaves them; C copies a permutation by `memcpy`, and here
  LLVM vectorizes the loop that copies it. The flips and the run
  through the permutations are `unbounded`. As first written, the loop
  that turns the items jumped to the next permutation from its branch;
  the compiler faulted there (`failing.md`, B37), and the type declared
  for the loop's value read the count as before the loop when the loop
  left the outer one by `break` (B36). The loop now exits with how it
  ended.
