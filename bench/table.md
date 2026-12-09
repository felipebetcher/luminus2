# The table

Instructions retired by each program here and by its C, built as
`CLAUDE.md` says, on arm64-apple. A row is measured again when a change
reaches what its program runs. Each count holds the start of a process,
about 10.5 million instructions of the loader, in both columns.

| Program | Here | C | Here over C |
|---|---:|---:|---:|
| `found`: ten million searches of `binary_search.lus` | 398,942,898 | 409,014,841 | 0.98 |
| `address`: a cell's address read each turn of a loop that writes it | 100,939,984 | 100,886,864 | 1.00 |
| `relaxed`: ten million relaxed loads of a cell that escapes | 51,035,492 | 50,903,148 | 1.00 |
| `scan`: 1,000 counts of one byte over 1 MiB | 2,213,544,099 | 2,213,524,917 | 1.00 |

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
