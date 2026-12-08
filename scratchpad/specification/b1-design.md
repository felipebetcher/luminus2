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

## The second cause, designed

Probed: the meeting carries no record. `parts` is taken apart where the
loop begins, and the loop carries its three fields as tokens with no
name, in order: `count` (an access, four arguments), `key` (no
argument), `shell` (seven). The shell's `taken` is `[.(key)]` at the
entry, the token `key` before it. At the head, the body reads `key` as
its carried binder (`Rebinding`), and the part for `taken` is a function
of the written variables and the opened binder only (`part_unknowns`,
`Body::spine`). So its value at the entry, written in the body, is out of
the part's scope, and `solve` answers no (`Unwritten::OutOfScope`).

**The rule.** A part of the type of a value the loop carries is a
function of the binders before that value in the join point's
telescope: the written variables, the opened binder, and the values
carried before it. A carried type is typed over the binders before it
(values.md, `loop`, The carried type: a part is kept at its value at the
entry, and here that value names a token carried before), as every
telescope is. Only a part kept or following a written variable reads the
new binders; an opened part is a field of the opened binder as before. A
part whose type of place reads a value carried before it cannot be a
field of the opened binder, which stands before what is carried, and is
not opened: the head refuses it as it does today.

**Where it lives, and every reader of a part's spine.**

- `signature.rs`, `part_unknowns`: the function type of each part's
  unknown takes, after the written variables and the opened binder, the
  values carried before its own, each at its carried type with its own
  parts applied to the binders before it. That type is written today
  inside `signature` (`Place::Carried`); it becomes one function both
  call, so the join point and the parts read one writer of a carried
  type.
- `signature.rs`, `Place::Carried`: the parts are applied to the binders
  up to the value, not up to the opened binder.
- `join_point.rs`, where the body enters: the binders handed to
  `heads::enters` run to the last value carried.
- `heads.rs`, `Body`: `spine` holds those binders, the opened binder
  kept apart (`value_of` reads it as the spine's last today); `solve`
  solves each part over the spine up to its own value, by the place of
  its value among what is carried (`Part::carried`).
- `mend.rs`, `mended_at`: the shell's `taken` and family are read where
  the step stands (`where_it_stands`), so a part the mend rests on is kept
  and solved before `named_tokens` reads it.

- `loop_heads.rs`, `path` and `holds`: a call answers each value carried
  before a part that the part's value at the entry names, and a part
  kept is compared there with that value read over the tokens the call
  gives (`given_before`), as a written variable is read as its current
  value (`writes::telescoped`). Found in the build: a turn gives the
  binder of `key` back, not the `key` around the loop.

No other reader changes: `Rebinding` already writes a value of the scope
outside over every binder a call gives (`given`), and a call of the join
point is checked against its telescope by the rules. A shell that crosses
the exit of the loop is opened there, as at any meeting (`failing.md`,
D4).

**Built**: six readers, the five above and `holds`, with the program of a real loop in `tests/memory/`.

**A range carried through two loops** (`failing.md`, B17) is not this
cause. No part there names a value carried before it. The cut inside the
inner loop is a step that cannot wait, so it keeps the token's address
part at its value at the entry; the path out holds only the rest after
the first cell, at another address, and the head asks the token whole.
It is the keeping of a part a turn changes (values.md, `loop`: "Where a
turn changes it, the loop's list states the token as an invariant"), to
be read with the rewrite `through-loop`, which states no invariant.
