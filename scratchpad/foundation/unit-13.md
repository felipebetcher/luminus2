# Unit 13: places

Decision 1.11, as the structure of `s2 f2` and `s3 f1`.

## Where it stands

Built, on `unit/13-qxn33z`, with `check.sh` and the closing run passing:

- `places.rs`: a path is a root and steps, walked once; a read, a write
  and `.pointer` consume it. The path part of `operand`, `loops::write`
  with `written_through`, `cells::element` and `cells::address_taken`
  are gone.
- Which binder has a cell: one more output of the walk of `blocks.rs`
  (`Uses::addressed`), decided by the binder's type where it is bound
  (`places::has_cell`), for a statement's local, a field a pattern binds,
  a parameter of a function or a lambda, a field of a branch. A type that
  holds an `Array` gives no cell.
- `records.rs` writes a field of a local with no address at any depth.

Left: `expression.rs` split by subject (`s2 f5`), after unit 8's parts A
and B are on `main`, since both change that file:

- `casts.rs`: `transport` to `casts_over`;
- `statements.rs`: `Writing` to `block_type`;
- `functions.rs`: `function` to `warn_defaults`;
- `signatures.rs`: `Item` to `binders_to`;
- `tuples.rs`: `tuple_type` to `tuple_of`;
- `constructors.rs`: `former_applied` to `marked_type`.

## Rows

- a4.9, a4.10, a4.11, a4.12, a4.13 (lines 8, 12, 16), a4.14, a4.31, the
  `move_field` half of a4.4, `defect_after_operand`, `param_ptr`: pass,
  in `tests/memory/{paths,binders,fields}.lus`.
- a4.8: the writes are built; over a full `free` cell they need
  forgetting by the equation form, unit 26 (a4.6, a4.7).
- `paths.lus:10` as the audit wrote it needs a fact `FilledCells(cells)`
  found, which no hypothesis is (`found_in_scope`): `Full`, unit 32.
