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

No other reader changes: `Rebinding` already writes a value of the scope
outside over every binder a call gives (`given`), and a call of the join
point is checked against its telescope by the rules.

**Built** on the branch `f6/parts-over-carried-values` (`8e980ec0c`),
with a sixth reader: `holds` (`loop_heads.rs`), where a call answers each
value carried before a part that the part's value at the entry names, and
a part kept is compared with that value read over the tokens the call
gives, since a turn gives the binder of `key` back. It is on `main`'s
base on the branch `f6/parts-over-carried-values-on-main`, with the fix
of F.9 below (`a6f9d28f5`).

## F.9: a step that reads the index at a log

An index the token's former declares a log is `join(t0, E)` at the
head, `t0` the index at the entry and `E` the part, the unit at the
entry. values.md, `loop`, The carried type: "A step that reads the index
reads `t0` under what the turns add, and keeps nothing for it."

**Why `stream.lus` failed.** Probed, with a trace where the part was
met: no step of `writes` read its index. The relation of two addresses
(`relation.rs`) kept an address part. Keeping it (`heads::keeps`, then
`solve`) writes the part's value at the entry over the body's binders
(`quote_over_spine`). With F.6, those binders hold the `Effects` carried
first, of type `Effects(join(t0, E))`, so the writing met `E`. The rules
note each unknown a reading meets, and the door (`where_it_stands`) took
what the keeping met for what the relation read, and kept `E` too. The
turn adds to the log, so its call said LUS2001. The rule: what a keeping
meets is the keeping's, never the step's. `keeps` takes back what
`solve` met (`met_so_far`, `unmet_since`), four lines. On the branch
`f6/parts-over-carried-values-on-main` (`a6f9d28f5`), `stream.lus` and
`halves.lus` pass, the quick run passes (912 programs, 0 failed), and the
20 meetings are 0.

**Which steps read a part at a log, and which can wait.**

1. A search for a token whose index is a hole, as a call's `effects:
   Effects(done) = _` or a result's `Effects(append(_, done))`: the hole
   takes `join(t0, E)`. It reads nothing of `E`: nothing waits and
   nothing is kept.
2. A comparison of the index with an index written, as an exit that
   gives the token at `Effects(t0)`: it rests on the value of `E`. It
   takes nothing apart: it ends its path, and nothing after it reads its
   answer, so it can wait. The decision closes `E`, and the comparison
   is taken up then. Today the search cannot wait, and the door keeps `E`
   there. The answer is the same: where every call gives the unit, `E` is
   kept, as the decision keeps it; where a call adds, the program is
   refused either way. Only the place of the error differs: LUS2001 at
   the call, where the text puts it at the exit, "where more is asked
   ... with a note at the call that opened it" (values.md, What is
   written).
3. A step that takes the index apart, as a proof that reads the events
   done or the turn of a server loop (`log_entries::taken_off`): it cannot
   wait, and it reads the index with `E` open.
4. A step that meets `E` only through a type, the type of a binder or a
   keeping's writing over the binders: it reads no index. This was the
   cause above.

**What "open" is for such a read.** The head holds `E`, an unknown not
solved, until its decision. A step reads it as it stands: `join(t0, E)`
is stuck on `E`, so the step sees `t0` and the log's laws, and nothing
of what the turns add. An answer found so holds whatever `E` becomes
(`found_where_it_stands`). A step that finds nothing so refuses where it
stands and keeps nothing: `keeps` answers no for a part with a log. The
decision closes `E`, kept at the unit or opened to a field of the opened
binder, and wakes what waited on it.

**Why `stream.lus` passes.** In `write_all`, the turn of `writes` calls
`S.write`, which adds to the log. No step reads the index but the exits,
which give `effects: Effects(append(_, done)) = _`, a hole (case 1). So
`E` is opened: "What no call changes ... is kept of the type at the
entry ... The rest is opened" (values.md, What is written).

**Why `halves.lus` passes.** In `sum_of`, the loop `cells` adds nothing
to the log. `checked_sum` takes no `Effects`, and the path that calls
`exit` gives an `Exited` and has ended (syntax.md, `match`, A path that
has ended). Its exit gives the `Effects` at `Effects(done)`, `t0` (case
2). Every call gives the unit, so `E` is kept, "What no call changes ...
is kept of the type at the entry", and `join(t0, unit)` is `t0` by the
log's unit, so the exit fits.

**What VeriFast does.** Read: `src/verifast.ml`, `WhileStmt` with
`LoopInv`, and with `LoopSpec`. With an invariant, the heap chunks the
invariant does not name stay outside the loop and come back unchanged
after it: a part kept. What the invariant names is produced again at each
turn with fresh symbols for its `?x`, and the body reads only what the
invariant states of them: a part opened, read as it stands. No step of
the body fixes such a symbol. A ghost trace the body appends to is
written `trace(?t) &*& t == append(?added, t0)`, which is `join(t0, E)`.
With `LoopSpec`, each variable the body assigns gets an `old_x`, its
value where the turn began, and the postcondition relates the end to it:
`t0` is that `old`. Adapted: the decision does what VeriFast leaves to the
invariant written by hand, and a log's part is always the existential,
never fixed by a step. Viper is set aside: its loop rule is the `LoopInv`
form, and it adds nothing for a log.

**The rest of the rule, built.** No step keeps a part at a log
(`heads::keeps`). A step that takes the index apart reads it with `E`
open. A request that compares the index waits on `E`. What becomes of it
depends on where it stands:

- At an end of a path, the request waits for the decision. The press of
  the end stops on a part of a head begun since its meeting began, and
  the end waits on that part as a step that ends its path
  (`Step::Leaves`). It is taken up where it stood once the head is
  decided, which comes before the exits' meeting is decided (`meeting.rs`,
  `met`; `stages.rs`, `Boundary::heads_since`). Where `E` is kept, the exit
  fits. Where it is opened, the error is LUS4018 at the exit, with a note
  at the call whose turn added to the log (`heads::opened_at`).
- In the body, the rest of its block reads what it took, so it cannot
  wait past its statement. The end of a statement keeps `E` where a
  request waits on it (`heads::kept_where_requests_wait`), unless the
  statement is the value of an end of a path (`ValueOfAnEnd`), or an end
  that left the statement waits on `E`. A press where other paths meet,
  or where a statement decides for its block, keeps it too
  (`kept_where_pressed`). There a call that adds is LUS2001 at the call,
  as before.

A request in the body that waits until the decision would let a program
accepted now say more: by values.md, "What the body asks at a call waits
on what the call gives", the error would stand at the request with a
note at the call. It does not wait today. A call of the loop reads what
its path leaves, and the place a waiting request keeps leaves tokens of
no type yet: reading the path then breaks the count (probed). This is
C7 in `failing.md`. The program is
`tests/loops/an_exit_reads_the_log_once_the_head_is_decided.lus`.

**A range carried through two loops**, which `through-loop` showed
beside B1, was no part of a loop's head. Its smallest program carried no
range: a loop given as the value of another loop's `break` was walked
with no type, as a value with a type of its own, so its value's type
waited, the token around both waited at its meeting, and the statement
after them found none. A loop takes the type expected of it and hands it
to its exits, as a block and a `match` hand it to what they end in
(values.md, `loop`, Exits: "The value has the expected type"), and the
program passes (`tests/loops/a_loop_given_as_the_value_of_a_break.lus`).
