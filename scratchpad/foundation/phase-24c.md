# Phase 24c: where paths meet

The plan, for the coordinator to read.

## What the compiler does today

Measured on small programs before designing:

- **A value read of a cell at a way out.** At three of the four ways out
  of a block that holds a cell, the cell ends before the value is read:
  an end of a part (`loops.rs`, `end` then `exit`), a `break(x)`, and a
  branch after `else` that ends a part. `x` of a local with an address is
  then LUS4018, "the token went here", at the `end_cell`. Only the plain
  end of a block (`ended_value`) binds the value first. So the owe is not
  only three copies of one rule: two of the three copies are wrong.
- **Tokens do not leave a `match`.** A branch whose call gives back a
  token leaves it in the branch: after the `match` the search finds
  nothing (LUS4018). Nothing writes LUS4023.
- **Tokens do not come back from a loop.** `handed_out` gives back only
  the accesses to cells and the tokens read after the loop by name, so a
  token found by the search after the loop is LUS4018, even one the loop
  keeps at its type. A token that changes its type each turn is LUS4018
  at the call.

## The design

Three mechanisms, each written once.

### 1. One way out of a block

`leave` (new, in `paths.rs`) is the one point where a path leaves a block,
whatever the way: the block's own end, an end of a part in work, a call or
`break` of a loop, a branch after `else`. It does, in order:

1. names the value (and the entries of a jump) as a statement with no
   name, where something after it must stand before the value is given;
2. ends the cells bound since the depth the way leaves to, the last first;
   the depth is read off the way, in one place;
3. answers the meeting the way goes to (below), and gives the value.

`ended_value`, `ending_cells` and the two `ended_at` calls of `end` go;
`rows.rs` and the block's end call `leave`. A new way out is a variant of
`Way`, which does not compile until `leave` says its depth.

### 2. A meeting: what crosses where paths join

A **meeting** is the place several paths' ends join, with what crosses it:
the written variables, the value, and the tokens, each token at a type
whose differing parts are **opened** (erased fields or binders before it).
There are two kinds:

- **After** a part: the ends of a `match`, of a block with exits, of a
  label's entry, and the exits of a loop. The first end that falls
  through fixes the tokens that cross: the tokens live there, but an
  outside token no end spent. At every other end each is a request of the
  search at the type so far, its opened parts open; where none answers,
  the token of its former that keeps the most of it, and the parts that
  differ open. A token left at an end that nothing asked is LUS4023.
- **At the head** of a loop: the carried tokens, at their carried types,
  which the rounds open (section 3).

**How two types compare** is one function, `generalize`, for both kinds:
the comparison of `values.md`, The carried type (Parts, Well formed,
Shared, Following). It is anti-unification, the least general
generalization of Plotkin (1970) and Reynolds (1970): two terms are
compared from the top, a disagreement becomes a variable, and the same
pair of disagreeing subterms is the same variable (Shared). Following is
the written variable whose value is the pair at every path. Time:
O(the parts of the two types) per comparison; space: one entry per
opened part.

**An after-meeting waits in place of walking twice.** Which tokens cross
and what opens is known only when every end has been walked, and the
result type of the part is what each end is checked against. Walking
the `match` once to find out and again to write it would cost twice per
level of nesting, and undo every `match`. Here the part's result type is an
unknown made outside it, and each end's term is a step of the walk that
waits on it (`walk.rs`, a new `Step`): the end walks its value, ends its
cells, and asks the search for the tokens of the meeting so far, then
waits. When the part's walk is done the meeting is decided, the result
type solved, and each end taken up where it stood: its value alone where
nothing crosses and nothing is written (the term as today), else the
tuple of the written variables, the value, the opened parts and the
tokens. Each branch is walked once; nothing is undone.

**An opened part after a `match`.** Where the scrutinee is a variable
and the `match` is one level, a part the branches leave different is the
`match` of the scrutinee over them, written in the type of the token, so
a later `match` on the same variable reads it back; this is the
conditional snapshot (`ite`) that Silicon writes where two branches of a
verifier join (Schwerhoff, ETH thesis 2016, state merging). Otherwise it
is an erased field of the value of each end, a value with no name after.

**The language changes in one place.** `syntax.md`, `match`, Tokens, says
that contents of accesses open and any other difference is an error. The
same comparison as a loop's opens any part that differs: a token
`Count(n + 1)` on one branch and `Count(n + 2)` on the other comes out as
`Count(k)` with `k` erased, where today's text refuses it. That is one
rule of where paths meet in place of two, and it accepts more programs at
no cost (an opened part is erased). The contents of an access are one
case of it: `.Initialized(1)` and `.Initialized(2)` compare by one head
and open the value, which is "every branch left it full, it is
`.Initialized` of that"; `.Initialized(v)` and `.Uninitialized` open the
content.

### 3. Rounds of a loop: walking a body again

The carried type is what the body reads, so a round that opens a part
must check the body again (`values.md`). That is the one place a walk is
given up.

**A round writes into what is dropped whole.** No list of fields to
remember. The state a walk changes is of three kinds, each held by its
type:

- **Tables the kernel owns**, the region and the log of the count: a
  checkpoint and its rollback, by lengths, as today.
- **Unknowns and the steps that wait**, which terms name by number: the
  trail of `Attempt` (`elaboration.rs`), as a comparison given up uses
  today; an unknown made in the round is dead.
- **What a walk leaves for later**, every log the elaboration appends
  to (diagnostics, what is not checked, members lifted, reasons, leans,
  late values, holes kept, the join statement in the front): one value,
  `Records`, which a round is given empty and which is dropped whole
  where the round is given up. Where it is kept it is absorbed into the
  one around it by a function that names every field with no rest
  pattern, so a log added later does not compile until it says how it is
  kept. A log outside `Records` that a walk appends to is the defect this
  rules out, and the module says so where `Records` is.

Everything else a walk touches is scoped and put back by the form that
entered it, on every path, errors included: the scope, the fronts, the
parts in work, and the maps keyed by a local (`cells` among them), since
a local is an index of the region and comes again after a rollback.
Collection still runs inside a round: a run begun after a checkpoint
moves only its own young values.

A round is walked so; where it opens nothing it is kept, else given up
and the loop walked again with what it opened. What an inner loop or
part found is kept by its node across the rounds of the one around it.

Why a walk again at all: the carried type is what the body reads, so a
choice made under one carried type (a token found, a hole decided) does
not stand under another. Undoing is where state escapes, so it is kept
to the one form that cannot avoid it, a loop whose tokens change type,
and what it undoes is held in the three kinds above: the region and the
count by the kernel's lengths, unknowns by the trail, and every log in
`Records`, given empty and dropped whole. Bound: `1 + N(V + 2)`
rounds, as `values.md` says; a loop whose tokens keep their types takes
one round, and its trial is then kept, at the cost of the trails.

**Which token comes back**, at a call and an exit, is the request of the
search at the carried type with its opened parts open, else the token of
its former that keeps the most of it (`generalize` reads "keeps"), else
LUS4023 where no one keeps the most, LUS4001 where none of the former is
left. After the loop every carried token comes back, at its carried type
over the opened parts as at the exit taken, but one the value of the exit
took (`handed_out` goes: which come back is the meeting's).

### 4. What the search is asked at a call and an exit

A token a use on the path spent is a request of the search there
(`carried_operand`, as today). A token carried in a field of a local (a
tuple a call gave back, not opened) is carried as the whole local: where
its token field was spent, the local is given as the tuple of its fields
with that field asked of the search.

## Kernel

No new form and no new rule: opened parts are erased binders and fields,
the meeting is tuples and statements that open them, the `match` of the
scrutinee is a `match`. So no operator of the oracle is owed. The writer
gains what a trial needs (a sequence cut back to a length) and the term
of a one-level `match` over values written per branch.

## Order of the work

Each a commit, with `check.sh` before it.

1. `leave`: one way out, and programs for the three defects above.
2. `generalize` and the after-meeting by waiting: tokens leave a `match`,
   a block with exits and a label's entry; LUS4023; programs.
3. The exits of a loop: carried tokens come back; tokens of invariants
   leave as after a `match`.
4. The trial of a walk and the rounds of a loop's head: opening, shared,
   following; `values.md`'s `tally` and `fill` as programs.
5. A token in a field of a local carried as the whole local.
6. `language/` (`syntax.md`, Tokens; `values.md`, the cost), the
   elaborator's `CLAUDE.md`, `architecture.md`, and the owes of this file
   moved next to the code.

## What I watch

- Every `match` and every block with exits becomes a part in work with a
  result unknown, so the whole suite runs through the new ends. The term
  where nothing crosses is the term of today, which the test of meetings
  compares.
- A `match` whose scrutinee's type waits is taken up late (`walk.rs`): its
  meeting is decided where its walk ends, not where it was written.
- A trial must give up everything a walk appends; a list of the fields of
  `Elaboration` and of the writer, each said kept, cut back or scoped,
  stands at the top of the trial, so a field added later is read there.
