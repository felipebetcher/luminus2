# B1: an address read where the search stands

The design of the fix of `failing.md`, B1, the 38 meetings of
`through-loop`.

## The cause

A token a loop carries is typed at the head as its former over parts,
one unknown for each argument (`heads.rs`, The parts). Its address is
then a part `P`, an unknown with no steps. The search keeps such a token
under no root (`addresses::Root::PartOfAHead`), so a search at any
address reads it. The address is read once, before the comparison
(`addresses::read`): its root is `P`, and it has no steps.

`relation` (`relation.rs`) compares the two roots through the door
(`converts_where_it_stands`). The comparison of `at` with `P` waits on
`P`, so the door keeps `P`: it solves `P` to its value at the entry, as
a step that cannot wait must (`heads.rs`, A step that cannot wait). Then
it compares again: `at` with `at_offset(at, i, count)`, apart. The
relation answers `Other`, and the request finds the two of two types
(LUS4008).

The part was kept because the relation rested on it. But the address
the relation compares was read before the part had a value, and is not
read again. Its root is now an address with steps, which the relation
never sees.

## The rule

An address is read where the step that compares it stands. A root that
is a part of a loop's head, once kept, is the value it was kept to, an
address with its own root and steps. The relation reads the root again
whenever a comparison of the roots fails, and goes on with the steps
the root gained in front of the steps it had. It stops when no root
gains a step. Each part is kept at most once, so this ends.

This is how VeriFast reads a loop (read: `src/verifast.ml`, `WhileStmt`
with `LoopInv`). Only the variables the body assigns get fresh symbols
(`block_assigned_variables`, `get_unique_var_symb_`). A chunk the
invariant produces at `arr + i`, with `i` not assigned, keeps that term,
and its structure is what the solver reads. Here, the part kept is the
unassigned variable: its value is the term at the entry, and the
relation must read that term's steps as it reads any address.

## Where

- `addresses.rs`: `read_again(check, &Address) -> Option<Address>`.
  The root is read as an address (`read`). Where it gains steps, the
  result is that root with the gained steps, then the old ones, merged
  (`merged`, so a range under a range is one range). Otherwise none.
  Reading a root that is a local costs one `read_through` and one
  `address_step`.
- `relation.rs`, `relation_here`: where the roots do not convert, each
  address is read again, and the relation is asked again of what was
  read. Only where neither gains a step do the roots answer `Apart` or
  `Other`.

No other reader changes. The key a token is kept under stays its root
as it stands (`addresses::key`), so keeping reads nothing of a part.
Only a search whose comparison rests on the part keeps it.

## Cost

One more `read` of each root, only where the roots do not convert:
O(the steps the root gains, and the equations of the root's sides).

## What the run showed

The 18 of `range_after_the_first_cell_of_a_token` pass: 38 meetings
fail, then 20. The 20 left are all `mend_named_by_a_field`. Its 14 of
LUS4008 now say LUS4018 at the mend, and its 6 of LUS2002 are unchanged.

They have a second cause, which is not the reading of addresses. The
program carries a record `parts: (count: Access(...), key: Key, shell:
Shell(at, v, taken = [.(key)]))`. The type of the field `shell` names
the field `key` before it. At the head, each argument of the shell's
type is a part, an unknown made in the join point's telescope where the
binder `parts` stands (`signature.rs`, `signature`). So the part for
`taken` is made outside the record's fields, and no value of it can name
`key`. Its value at the entry is `[.(parts.key)]`. Written in the body,
that is the binder's own field, and the binder's type holds the part.
Probed: the mend's reading of the shell's type rests on two parts, and
`keeps` keeps one and answers no for the other, `taken`, which stays
open. Read, not probed further: `solve` answers no where the value
cannot be written there (`Unwritten::Occurs` or `OutOfScope`). So the
part is not kept, the mend reads no
token named in `taken`, and it refuses (LUS4018). Under a default or a
waiting `match`, the same request is left open to the end of its
statement (LUS2002): read so, not run.

The fix of the second cause makes a part of a field's type under the
binders of the fields before it, as a telescope does, so that its value
may name them. It is a design of `signature.rs` and of the solving of a
part against a spine that holds a record's fields (`heads.rs`, `Body`,
`spine`; `value_of`, `Rebinding`), and the mend must then read its shell
whole where it stands (`mend.rs`, `mended_at`: the family and `taken`).
Its size is not known. By the reading, every reader of a part's spine
changes, so it likely passes the 300 lines of the task.
