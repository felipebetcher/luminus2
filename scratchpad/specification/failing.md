# Failing programs

What the compiler says otherwise than `language/` at `6828d7efd`. Every
program below was run there, with
`compiler/target/debug/luminus check --root std=library PATH`, and the
meetings with the net, `pairs=all`. Git keeps what was closed.

The quick run passes: `programs: 921 programs, 0 failed, 0 owed`. `OWED`
is empty. What fails is in three places: the closing run (B39),
`tests/meetings/waits.txt` (B40), and the small programs below, which
no test holds.

"Read" means the function named was read and the claim follows from it.
"Probed" means small programs were run to narrow it. "Not read" means
only the error is known. A size counts the files and the lines a fix
would touch, a guess from the reading, not a fix tried.

| # | What | Today | Cause | Size | Difficulty | Matters for |
|---|---|---|---|---|---|---|
| B29 | A loop whose body takes no token, after a record opened into names that is read whole after the loop | LUS4001 twice, at the loop and at the record | read: the loop hands every token of the scope (`loops/handed.rs`, `handed_locals`), and one no path takes comes back with no name | `handed.rs`, the loop's meeting | needs a design | neither |
| B34 | A loop inside a loop that names it as the outer one is named, a token carried | LUS4018 at the inner loop, "no token in scope answers `Access(p, _(_))`" | probed: with another label it passes, and the name of the value bound does not matter; not read | unknown | needs reading | the rewrite `through-loop` of any program whose own loop is named `meeting_loop` |
| B35 | An `else` branch that ends a block of the heap, in a function with no `Heap` | LUS9003 at the branch ("reads what is not known yet") where LUS4018 is due | not read: with the `Heap` taken and given back the function checks | unknown | not read | neither |
| B37 | A read of a cell in an inner loop whose branch jumps to the outer loop, the accesses carried by both | LUS9003 at the read: "the search's reading of the path and the count's parted" | probed, not reduced: two smaller programs of the same shape check | unknown | not read | `bench/fannkuch.lus`, written with the jump after the inner loop |
| B38 | The tokens of `main` under `luminus check` | LUS4018 at the first call that asks the `Mask` or the `Obligations` of `main` | probed: `build` and the runner give them; `check` does not | the command `check` | not read | `tests/concurrency/main_holds.lus` fails under `check` |
| B39 | A `match` on a token whose index a pattern refined, in a loop inside a loop | LUS9003 at the `match`, `quote.rs:174` | read: the end of the block decides a binding set aside (`luminus_checker_asking`, `actions.rs`, `settle`; `writes.rs`, `settle_late`), whose value names a local of a type that waits out of the scope of its unknown; the escape is said as a fault. With one loop, or with a binding `.Held = is;` in place of the `match`, it passes | unknown | needs reading | 2 meetings of `tokens/a_token_refined_by_a_pattern_in_the_body.lus`, `reduce-binding-pattern` with `through-loop` in either order |
| B40 | `spawn` of a state bound to a value made in a block or a `match` | LUS4018 at the `spawn`: "no token in scope answers `_`: none of its former is in scope", the token gone to the value the block ends in | probed: with the state a literal bound directly it runs; the same with a `u64` state, so no layout is in it; not read | unknown | not read | 2 meetings of `tests/concurrency/a_held_state_crosses_to_a_thread.lus`, `bound-local` and `under-match` (`tests/meetings/waits.txt`) |
| B41 | An end of a part that writes a local, after a write of it, where a type is declared for the part's value | LUS3001 or LUS2001 at the end: its value is asked over the local as the part began, or as the loop's head binds it (`count✝`) | read: `path_end.rs`, `leave`, and `meetings/meeting.rs`, `value_asked`, ask the value at `Ends::value`, which no end reads again over the current values | the ends of a part, `writes.rs` | needs a design, and the text for a block and a `match` (in the entry) | the neighbours of `loops/a_declared_value_of_a_loop_that_leaves_an_outer_one.lus`: three loops deep, a block or a `match` that leaves an outer loop |
| B6 | A token at a range whose count is the one asked only by arithmetic | LUS4001 after a cut, LUS4008 with none | decided equality built (a call cast along a position its result reads); the search not: the type asked holds the content at the other count, and a cut piece's content escapes from the proof of the whole type | `address.rs`, `sliced.rs`, `proof_casts.rs` | needs a design of the search's cast (in the entry) | neither |
| C7 | A request in a loop's body that asks the index at a log as it was at the entry, where a call of the loop adds to the log | LUS2001 at the call that adds | read: the end of the request's statement keeps the part (`kept_where_requests_wait`); a request left to wait leaves a token of no type, and the next request finds none (probed) | `waiting.rs`, `heads.rs` | needs a design | neither |
| E1 | What the plain tuning holds on `examples/lanes.lus` and `examples/tagged.lus` | not compared: a budget passed under a tuning is no answer, and the run names the definitions (4 under the plain tuning, 9 where binary answers by its definition) | measured: about 20 bytes resident a step under the plain tuning; two defects in the entry | `machine.rs`, `opening.rs`, the region's tables | two defects, not fixed | a cache: answers written that nothing reads |
| E2 | `an_address_moved_back...` decides again a goal a hole proved before | 7.09G as written | read: four of five holes of the law decided twice; the first repetition, a call that computes nothing read again, is removed | the driver and `SearchKept` | designed in the entry | a cache, as E1 |
| E3 | A part asked of several pieces, compared by `q <= p` | `arc.lus` 39.2G | read: a goal that fails runs its whole tree of cases; the certificate of the other side, at hand, may not end it | none: the tree is the one the text asks | read and left; each comparison is asked four times at its node, not read | neither |
| E5 | A search that nests a hypothesis a level | LUS9002 at 225.6G instructions, 840 a step | measured: the levels share one reading of their hypotheses; what is left is flat | none: the depth the steps reach is the program's | built | neither |
| E6 | A block whose count computes to a number, held cell by cell | LUS9002 at 65,536 cells of a record that holds a proof; 2.3 GB at 65,536 words | probed: the cost grows with the count; a count the check cannot compute costs nothing more | unknown | not read | `bench/matmul.lus` and `bench/jump.lus`, written around it |
| F2 | X: writers that announced the subject after the part | no program, before the fix or after | read | done | fixed at each writer | neither |
| F5 | `merged` reads `natural_sum` as offered | no program | read | small | a run without the role grows unbounded first | neither |
| G1 | The marks of an attempt still written by hand | no program fails | read and measured: the two copies restore nothing in the quick run | `luminus_structures`, `kept.rs`, the walks, `ends.rs` | designed in the entry: stacks of work as brackets, `ConversionKept` by `parts!`, `Judged` a closure | neither |
| G2 | The layers of the rules after the ports | no program fails | read | unknown | needs a design | neither |
| G3 | What an order of the work still reaches | no program fails | read: no program found; nothing refuses the next reader or the next order | the door `as_it_stands`, `Readings`, the walk of 4 forms | designed in the entry | a cache: an answer read "no" of an unknown |

## Refused where the text accepts

### B40. `spawn` of a state made in a block

```lus
threads = std.threads;
(Event, Effects, exit, Exited) = std.effects;
(Signal, Obligations) = std.threads;
(ThreadId, Mask) = std.invariant;
Same = function (state: u64) -> Type { u64 };
same = function (state: u64, thread: ThreadId, end: Signal, done: List(Event), effects: Effects(done), root: Mask(thread, .Top), obligations: Obligations(thread, [end]))
    -> (effects: Effects(append(_, done)) = _, root = _, obligations = _, result: Same(state)) {
    (result = state)
};
main = function (effects: Effects(.Nil)) -> Exited {
    state: u64 = { made: u64 = 5; made };
    got: u64 = match threads.spawn(state, level = .(first = 1, second = 0), run = same).made {
        .Ok(value = worker) { threads.join(thread = worker).result }
        .Error(reason = (back)) { back }
    };
    exit(status = got)
};
```

`luminus run` says LUS4018 at the `spawn`, the token gone to `made` at
the end of the block. With `state: u64 = 5;` it runs and exits 5. The
text gives a block the value of its last expression and keeps no token
of a local past it (syntax.md, Blocks): nothing `spawn` asks is in
`made` alone. Not read further.

### B6. A range that ends where the token ends only by arithmetic

LUS4008 with no cut ("the two are not of one type, and no equation of
them can be stated", `request.rs`, `decided`), LUS4001 after a cut (the
piece after the count asked holds no cell, and nothing takes it). The
text proves the address asked the same as the token's "by conversion,
then by Decided equality, whatever the type of the argument" (tokens.md,
The search), and casts the token along the equation of its type and the
one asked, proved whole (proofs.md, Equal types).

Decided equality has the rule now (proofs.md, Decided equality: a call
cast along a position its result's type reads): a cast of a call that
waits is read as the same call at the arguments of the second type, and
is that call where the closure makes those arguments one
(`closure.rs`, `CastNode::Call`; `reading.rs`, `cast_of_call`); its
proof is the cast along the tuple of each argument and its equation
(`proof.rs`, `cast_of_call`). So `Holding(at_offset(at, i, count = r))`
and `Holding(at_offset(at, i, count = m))` are proved one where `r == m`
(`tests/equality/a_call_cast_along_a_position_its_result_reads.lus`).

What is left is the search. Built and taken back: a token whose address
is of another type compared whole with its type at the request's address
and the arguments before it (`address.rs`, `compare`), the token not cut
where the count is the one left by arithmetic (`sliced.rs`, `cut_by`),
and the cast to that type (`cast_fit`). Two things stopped it. The type
asked holds the token's content at the other count, `Content(Array(T,
m))`: a value of it is the content cast with its proof, which the search
must name in front before the type is stated, and the comparison of the
address writes nothing. And the content of a piece a cut made, a list
seen as an array, escapes from the proof of the two types decided whole
(`quote.rs`: its proof of length cannot be written in the hole), where
the cast of the address alone never wrote it. So the search needs the
cast of the token along the address and its content in turn, or a
comparison of the address at two types that states no type of the
token: a design of the search, not of the rules.

```
(Pointer, Access, at_offset) = std.memory;
external consume: function (k: Natural = _, at: ghost Pointer(Array(u64, k)), c: ghost Array(u64, k) = _, held: Access(at, c) = _) -> Unit;
same_range = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, m: Natural, sum: i + m == n,
    c: ghost Array(u64, truncated_difference(n, i)),
    tail: Access(at_offset(at, i, count = truncated_difference(n, i)), c)) -> Unit {
    consume(at = at_offset(at, i, count = m));   // LUS4008
    .()
};
```

```
(Pointer, Access, at_offset) = std.memory;
external consume: function (k: Natural = _, at: ghost Pointer(Array(u64, k)), c: ghost Array(u64, k) = _, held: Access(at, c) = _) -> Unit;
rest_named = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, m: Natural, sum: .Successor(i) + m == n,
    c: ghost Array(u64, truncated_difference(n, i)),
    tail: Access(at_offset(at, i, count = truncated_difference(n, i)), c)) -> Unit {
    consume(at = at_offset(at, .Successor(i), count = m));   // LUS4001
    consume(at = at_offset(at, i, count = 1));
    .()
};
whole_token = function (n: Natural, at: Pointer(Array(u64, n)), c: ghost Array(u64, n), tail: Access(at, c), i: Natural, inside: i < n) -> Unit {
    consume(at = at_offset(at, .Successor(i), count = truncated_difference(truncated_difference(n, i), 1)));   // LUS4001
    consume(at = at_offset(at, 0, count = .Successor(i)));
    .()
};
```

### B29. A token a loop takes on no path, out of a record read after it

LUS4001 at the loop ("`_` is used once, and a path ends without using
it") and at `state` ("used here again"). values.md, `loop`, Tokens: a
value used once "that the body uses and does not write enters the loop",
and the tokens a loop takes come back after it with no name. The body
here uses nothing, so nothing enters, and `state` is whole after the
loop. The compiler hands each token of the scope, since a request of the
body may take one where no name reads it (`handed_locals`, `tokens`), and
gives it back after the loop as a new local, so the path `read` of
`state` is spent. The design: a token no path of the loop takes is the
binder at every call and exit, and after the loop the local it was, as
a value that crosses a meeting unchanged is shared.

```
(Pointer, Access) = std.memory;
Half = (values: Pointer(Array(u64, 4)), items: List(u64) = _, long: length(items) == 4 = _, read: Access(values, items) = _);
not_read = function (state: Half) -> Half {
    (values) = state;
    meeting: u64 = loop meeting_loop {     // LUS4001
        meeting_loop.break(0)
    };
    state                                   // LUS4001
};
```

### B34. A loop inside a loop of the same name

syntax.md, Definitions: inside a loop "the name of a `loop` [names] that
loop", so an inner loop may take the name of the one around it, and its
`.break` leaves the inner one. With a token carried through both, the
inner loop is LUS4018 at its entry. With another name for the inner
loop it passes; the name of the value each binds does not matter. The
rewrite `through-loop` of the test of meetings wraps a body in a loop
named `meeting_loop`, so a program whose own loop has that name fails
there. Not read.

```
(Pointer, Access) = std.memory;

kept = function (p: Pointer(u64), hp: Access(p, .Uninitialized)) -> (hp: Access(p, .Uninitialized)) {
    meeting: (hp: Access(p, .Uninitialized)) = loop meeting_loop {
        meeting_loop.break({
            inner: (hp: Access(p, .Uninitialized)) = loop meeting_loop {   // LUS4018
                meeting_loop.break((hp = _))
            };
            inner
        })
    };
    meeting
};
```

### B35. An `else` branch that ends a block, with no `Heap`

At `3ce34f709`, LUS9003 at the `{` of the second `.None` ("this reads
what is not known yet, and the compiler did not wait for it"). The
function holds no `Heap`, so `allocate_array` finds none: LUS4018 is
due, as at the first allocation (tokens.md, The search for tokens; a
`Heap` is `= _` there, memory.lus). With `state: Heap = _` taken and
given back, the same function checks.

```
memory = std.memory;

two = function (count: u64) -> Option(u64) {
    .Some(value = (at = first)) = memory.allocate_array(T = u64, count).made else {
        .None { .None }
    };
    .Some(value = (at = second)) = memory.allocate_array(T = u64, count).made else {
        .None {                                  // LUS9003
            memory.deallocate_array(at = first);
            .None
        }
    };
    memory.deallocate_array(at = first);
    memory.deallocate_array(at = second);
    .Some(value = count)
};
```

### B37. A read in an inner loop whose branch jumps to the outer loop

At `3ce34f709`, LUS9003 at `c[r]`: "the search's reading of the path
and the count's parted: the search answered whether this token was spent
here otherwise than the count of the finished statement reads it", with
a note "the branch that ends here does not use it". The read takes a
part of the access the loop carries and gives it back (memory.md, At an
index); the branch after it jumps to the outer loop, which asks the
same access (values.md, `loop`, Calls). Not reduced: `bench/fannkuch.lus`
with its loop `rotating` written as below, the jump to `permuting` in
the branch, faults; two programs of 40 lines of the same shape (an
array read and written in the inner loop, another written by a call
before the read, a branch that calls the outer loop) check.

```
        loop rotating (
            low: 1 <= natural(r),
            high: natural(r) <= natural(n),
            q_cells: ghost Array(Item, 16),
            q_filled: Filled(q_cells),
            q_access: Access(q, q_cells),
            c_cells: ghost Array(u64, 16),
            c_filled: Filled(c_cells),
            c_access: Access(c, c_cells),
        ) {
            .Yes = r < n else { .No { permuting.break() } };
            (cells = turned, filled = turned_filled) = rotate(perm = q, r);
            left = wrapping_difference(a = c[r], b = 1).difference;   // LUS9003
            mutable c[r] = left;
            .No = 0 < left else {
                .Yes {
                    mutable permutations = wrapping_sum(a = permutations, b = 1).sum;
                    permuting(p_cells = after_flips, p_filled = after_flips_filled, q_cells = turned, q_filled = turned_filled)
                }
            };
            mutable r = r + 1;
            rotating(q_cells = turned, q_filled = turned_filled)
        }
```

### B38. The tokens of `main` under `luminus check`

At `3ce34f709`, `luminus check --root std=library
tests/concurrency/main_holds.lus` says LUS4018 at `idle();`. library.md,
`main`: the `Mask` of the first thread and its `Obligations` "are in
scope in `main` from its first statement, with no name". `luminus build`
of the same file and the runner accept it. So a program that calls a
function asking them is refused by `check` alone.

### B39. A `match` on a refined token in a loop inside a loop

syntax.md, `match`, Refinement, and values.md, `loop`, Tokens, as for
`tokens/a_token_refined_by_a_pattern_in_the_body.lus`, where the same
body passes with one loop, and with two where the token is taken apart
by a binding. Written as a `match` in a loop inside a loop, the check
ends in a fault: at the end of the block a binding set aside until then
(`settle_late`) is written in the scope of its unknown, and its value
names a local of a type that waits, which that scope does not hold. The
escape is turned into `Wrong::malformed` (`quote.rs`, `From<Escape>`).
Which binding and which local is not read.

```
(Pointer, Access) = std.memory;

Pair = type { (a: u64, b: u64) };

Is = tracked type (o: Option(Pointer(Pair))) {
    Empty: Self(.None),
    Held(
        p: ghost Pointer(Pair) = _,
        a: ghost u64 = _,
        b: ghost u64 = _,
        access: Access(p, .(a, b)) = _,
    ): Self(.Some(value = p)),
};

first = function (o: Option(Pointer(Pair)), is: Is(o)) -> (value: u64, is: Is(o)) {
    outer: (value: u64, is: Is(o)) = loop outer_loop {
        outer_loop.break({
            given: (value: u64, is: Is(o)) = loop turn {
                turn.break({
                    .Some(value = p) = o else { .None { (value = 0, is) } };
                    match is { .Held {          // LUS9003
                        (value = 0, is = .Held(p = p))
                    } }
                })
            };
            given
        })
    };
    outer
};
```

### B41. An end after a write, under a type declared for the part's value

At `30f0b991c`. values.md, `loop`, After the loop: "each exit gives a
proof over `count` as it is there". An exit after a write of `count`
gives it over `count` as the loop's head binds it:

```
holds = function (n: u64, zero: n == 0) -> u64 { n };
in_loop = function () -> u64 {
    count: u64 = 3;
    done: (zero: count == 0) = loop step {
        mutable count = 0;
        step.break((zero = _))   // LUS3001: `Equal(natural(count✝), 0)`
    };
    holds(n = count, zero = done.zero)
};
```

The end asks its value at `Ends::value` (`paths/path_end.rs`, `leave`,
at an end and at a `break`; `meetings/meeting.rs`, `value_asked`): the
type expected, read over the written variables as the part began, or
under a loop's binders as its head binds them (`writes.rs`,
`under_binders`). No end reads it again over the values it has. The
tuple the end gives then asks the value over those values (`writes.rs`,
`exit`), so a proof over the old values is refused there (LUS2001).
`decided_asked` reads the field over the current values, but only for a
meeting whose scrutinee is abstracted.

Three loops deep, a `break` of the middle loop after an inner loop that
leaves the outer one says LUS2001 at its value, `r✝` against `r`: after
the inner loop `r` is a parameter of the code after it, and the middle
loop's value is read over its head's `r`:

```
outer = function (n: u64) -> u64 {
    r: u64 = 0;
    loop going (high: natural(r) <= natural(n)) {
        start = r;
        held: (high: natural(r) <= natural(n), up: natural(start) <= natural(r)) = loop middle (high: natural(r) <= natural(n), up: natural(start) <= natural(r)) {
            first = r;
            deep: (high: natural(r) <= natural(n), up: natural(first) <= natural(r)) = loop inner (high: natural(r) <= natural(n), up: natural(first) <= natural(r)) {
                .Yes = r < n else { .No { going.break(r) } };
                .No = r % 3 == 0 else { .Yes { inner.break((high = _, up = _)) } };
                mutable r = r + 1;
                inner()
            };
            .No = r % 5 == 0 else { .Yes { middle.break((high = _, up = _)) } };   // LUS2001
            .Yes = r < n else { .No { going.break(r) } };
            mutable r = r + 1;
            middle()
        };
        .Yes = r < n else { .No { going.break(r) } };
        mutable r = r + 1;
        going()
    }
};
```

A block or a `match` refuses both readings of the type declared:

```
by_block = function () -> u64 {
    count: u64 = 3;
    done: (three: count == 3) = {   // LUS2001: `(three: Equal(count✝, 3))`
        mutable count = 0;
        (three = _)
    };
    count
};
```

asks the hole over `count` before the block, and the tuple then over
`count` after it; with `(zero: count == 0)` the hole fails (LUS3001).
After the part, `done` is bound at the type over `count` as the part
left it (`writes.rs`, `expected_after`). Which reading the text gives a
block and a `match` is open: values.md says it of a loop alone, and
syntax.md, Blocks, says the parts of a statement written before a block
"read what was there before it ran".

## Where the text decided and the compiler does not follow

### C7. A request in the body that asks the index at a log at the entry

LUS2001 at the call of the loop that adds to the log. The text gives two
sentences. values.md, `loop`, The carried type: "A step that reads the
index reads `t0` under what the turns add, and keeps nothing for it", and
"What the body asks at a call waits on what the call gives". By those,
the request waits for the decision, and where a call opens the part,
What is written puts the error at the request, "with a note at the call
that opened it". The same section says "A step that takes a value apart
where it stands cannot wait [...] A part such a step reads is kept [...]
a call that gives it another value is LUS2001 at the call". The
compiler reads the request as such a step past its statement: the rest
of its block is read under its moves, and the end of the statement keeps
the part (`heads::kept_where_requests_wait`). Left to wait, the request
keeps a place whose second name leaves tokens of no type yet, and the
next call of the loop reads its path through it: the count then breaks
(probed, `loop_heads.rs`, `path`). An exit waits and is refused at the
exit (`tests/loops/an_exit_reads_the_log_once_the_head_is_decided.lus`).

Probed with the part not kept (`settled_statement` in
`statement_end/ends.rs` with no call of `kept_where_requests_wait`): the
request waits, and the next request, `puts`, finds no token, since what
the waiting request leaves in scope has no type yet (LUS4018 at `puts`).
So the design lies in the search's waiting: a request whose answer is
known but whose comparison of the index waits on the head gives its
token with its type and leaves the comparison to wait (`waiting.rs`,
`left_to_a_default`).

```
(Effects, Event, puts) = std.effects;
external needs: function (done: List(Event) = _, effects: Effects(done) = _) -> (effects: Effects(done));
loud = function (done: List(Event) = _, effects: Effects(done) = _, limit: u64)
    -> (effects: Effects(append(_, done)) = _) {
    counted: u64 = 0;
    loop again {
        .Yes = counted < limit else { .No { } };
        needs(done = done);
        puts(text = "a");
        mutable counted = counted + 1;
        again()     // LUS2001
    };
    (effects = _)
};
```
## Costs and budgets

Instructions are counted with `/usr/bin/time -l`; the base of the
library, a file of one line, is 27.3G.

### E1. What the plain tuning holds

A budget passed is no answer (errors.md, Limits): a tuning changes the
work a check does, so the net compares no report of a tuning that passed
a budget the check as written did not, under any tuning, and the run
says at its end how many definitions each tuning did not answer, and
which (`runner/mod.rs`, `tuning_holds`, `UNANSWERED`). The check as
written must answer. What is then not seen is a shortcut that makes a
check end that would not end without it.

`net=programs tunings=all examples/tagged examples/lanes` names 4
definitions under the plain tuning (`lanes.lus` 277 and 278,
`tagged.lus` 55) and 9 where a function computed in binary answers by
its definition, within its bound of 2^18 steps. As written the costliest
definition of the two spends 14.3M steps; under the plain tuning, with
the budget raised to 2^36, the costliest of `tagged.lus` spends 626M,
and `lanes.lus` 277 passes `space` first: about 20 bytes resident a
step, 5.6 GB at 2^28 steps, 13.6 GB allocated and not freed, of which
the region's tables of nodes are 10 GB (neutral 3.5, rigid 3.2, frames
2.1 + 1.1, literals 0.5, closures 0.3, each a vector at its doubled
capacity) and the answers kept about those nodes 1.8 GB
(`KeptAnswers::keep_stuck`, `keep_through`).

Two defects found on the way, not fixed:

- Under the plain tuning the answers `Through` and `Stuck` stand for
  are written and never read (`machine.rs`, `Pending::Through`;
  `opening.rs`, `keep_waiting`): the shortcut gates their reading
  alone. 1.8 GB of the 13.6 above. `rules_of_computation.rs` reads
  `kept_through` with no gate, so writing them only under the shortcut
  changes what that walk follows; that reader decides first.
- The region's tables keep the capacity they doubled to, so what a
  collection frees is not given back: 13.6 GB allocated against 5.6 GB
  resident.

**The bound of 200 s a piece is gone** (`programs.rs`). It caught loops
of waiting work taken up and left in place (`9ac5a99ee`). Taking up a
step of waiting work now spends a step of the budget
(`Check::step_taken_up`, called by `unknowns::drain_since`, the one loop
that takes such work up), so such a loop ends in LUS9002. The one thing
no budget counts is the run of a built program (`runner/ran.rs`,
`Command::output`): a program that never ends holds its piece, and no
count of the compiler can bound it, since it is not the compiler's work.

### E2. The costliest programs

Counted with `perf stat -e instructions` on this machine, less the base
of the library (24.75G after, 25.39G before).
`concurrency/region_operations.lus` costs 3.18G as written (4.33G
before) and 3.78G with `stuck` off (206.9G before);
`memory/an_address_moved_back_to_its_own_number.lus` costs 7.09G as
written (8.32G before; the 64.6G above was counted on another machine
and before other fixes) and 7.46G with `stuck` off (19.3G before). The
quick run costs 791.5G (851.4G before).

The first repetition is removed. With `stuck` off, weak head opened a
neutral again at each comparison that met it, and nothing kept that the
call of a declared function at its bottom computes nothing: the memo of
the equation (`equation.rs`, `called_value`) kept a call's value by its
shape and not the answer "nothing", so each meeting read the equation
again, which reads each argument as a number, whose calls read theirs.
That answer is a waiting one, kept by the shape with what it read
(`memos.rs`, `Uncomputed`), and not kept where the computation met a
call inside its own computation.

The second is removed. Four of the five goals of the call of
`moving_back_to_own_number_restores_address` were decided before, at
the holes of the two `with_address` calls, and were decided again from
nothing at the law. A goal a hole proved is now kept by the number of
its shape, and a later hole of that shape is given the proof already
written, which the rules judge again where it stands
(`luminus_checker_goals`, `proofs_kept.rs`). The shapes of goals read
a member under two readings as one, as the atoms of the arithmetic
are, since two calls of one statement read a member through two
instances; and a goal's suspensions are forced before it is shaped.
A proof is read only where the refinement it read is in force and the
scope of its hole still begins the later one: a hypothesis bound to a
value is read through it, so the term written does not name it
(`computation/conditions_of_the_statement.lus`, `lost`). The scope is
more than the locals the search read, which no decider reports.
`moved_back` costs 5.31G past the base (7.02G before), and the quick
run 771.3G (786.7G before).

### E3. A part asked of several pieces, compared by `q <= p`

`library/arc.lus` costs 39.2G with the base. Its request of
`.Dropped(rest = mine + before)` asks part `mine + before` of the pieces
`mine` and `before`, and `part_compared` (`moves.rs`) compares each:
`Equal(before, mine + before)` fails in about 8 ms, then
`mine + before < before` fails in 250 to 300 ms in the debug build. The
goal of the other side, `before < mine + before`, is proved in 6 to 8 ms.

A goal that fails costs its whole tree of cases. The decider of its head
does not prove it at the root, so the driver splits what it waits on
(`cases.rs`): one failing goal is 25 goals, 5 the goal itself, 19 the
goal read over a new variable in the trials of a hypothesis alone, and
one `Empty`. A trial whose branch is not proved is no answer, so every
trial runs to its end. A goal that holds stops at its first proof.

The certificate of the other side does not end the search. With
`has < wanted` proved, the goal `wanted < has` holds only where the
scope contradicts, so each branch the tree proves is one it refutes. But
the text decides a goal by its own cases (proofs.md, Decided holes,
Cases), and the integers are split by cases too (Decided arithmetic).
Where the goal's own splits refute the scope and the arithmetic at the
root does not, the goal is proved and the piece holds the part; the
certificate would say short. Asking `Empty` in its place splits less,
and so may answer otherwise as well. The cost is the tree the text asks
for, and it stays.

What repeats is elsewhere: the eight failing goals are two goals asked
four times each. The constructor `.Dropped(rest = mine + before)` asks
four tokens of one address and one part, a `Seen`, an `Access`, an
`Allocation` and a `Stake`, and each kind is held in two pieces, of
parts `before` and `mine`. Each request compares its part with each of
its own pieces (`address.rs`, `taken`): the same two goals,
`mine + before < before` and `mine + before < mine`, for each kind. The
requests of one call are answered one after another (`search.rs`,
`search_call`), and each after the moves of those before it: the
second is asked with three more binders in scope, the pieces joined by
the first and what the join gave, and under a new refinement.

So the four are four questions. A request taken after another of its
call is answered after the moves of that one, and what they stated is in
scope for its goals (tokens.md, Where the search runs): a joined
`Access` states its fact 1 of the goal's atoms (`mine + before <= 1`),
which the first request did not have. The answer of the first is not
the answer of the second.

The cost is a constant factor, and it waits for the phase of costs. To
hold a failed goal once, the failure would be kept with what its whole
tree read: the hypotheses each goal of the tree read, the token facts
stated of them, and the refinement. It holds at a later goal of the same
shape where the scope of that goal gives the same reads: no hypothesis
of a head the tree looked up entered since, no fact stated of a token of
an atom the tree read, and the refinement in force. The driver collects
none of these today; each decider would report what it read, as decided
arithmetic does in the words of its failure.

### E5. A search that nests a hypothesis a level

```
Again = ghost type (n: Natural) { (small: n < 3, rest: function (more: n < 4) -> Self(n)) };
again = function (n: Natural, small: n < 2) -> Again(n) { _ };       // LUS9002
```

The search for the hole nests one level for each `rest`, each under one
more hypothesis, and never ends: LUS9002 at `steps` (2^28) is the
answer. It takes 225.6G instructions there, 840 a step; 454.7G and 1,694
a step before the levels shared one reading of their hypotheses
(`luminus_checker_goals`, `hypotheses_read.rs`), where each question of
decided arithmetic read every hypothesis in scope again and the search
paid the square of its depth. A goal now reads the hypotheses the goal
before it in the question was given once, and its own one more.

**The memory.** The peak is 736 MB, 497 MB before: the same steps reach
deeper, 2,040 hypotheses at 2^26 steps where 1,601 were reached, and
each level holds about 105 KB either way (`one_constructor_built`,
`one_constructor`). It grows with the depth, not with what is read.

**The constant.** The rest is flat: the machine's loop, the lookups of
kept answers, and allocation.

### E6. A block whose count computes to a number

At `e39a3ee0b`. A block of the heap allocated and freed at a count
written as a number costs the check in proportion to the count: 25.2G
instructions and 53 MB at 4 cells, 34.3G and 186 MB at 65,536. A loop
that carries the access to a slice of such a block, of a record that
holds a proof, `(value: u64, below: value < 4)`, costs 26.8G at 8
cells and 78.3G and 443 MB at 4,096 (two plain words: 26.5G and 37.1G);
at 65,536, in `bench/jump.lus` as first written, 510G and 5.3 GB pass
the budget `steps` at the loop and at the end of the block. There the
count is read from an array of numbers in `main`, and the block is cut
at it. A count read so with no cut, as in `bench/matmul.lus`, costs far
less: a loop of passes that reads and writes a block of 16,384 words
costs 39.7G with the count read, and 161.5G and 662 MB with it written
(53.6G at 1,024, 76.4G at 4,096). memory.md, Arrays: the content
`.Uninitialized` of an array "the checker takes as `[.Uninitialized; n]` and back with the
whole access only", and Forgetting goes "an array cell by cell, or
whole where its cells are not known one by one"; a count the check can
compute makes the cells known one by one. Probed, not read.

```
memory = std.memory;
(Effects, Exited, exit, open_heap, close_heap) = std.effects;

main = function (effects: Effects(.Nil)) -> Exited {
    open_heap();
    .Some(value = (at = left)) = memory.allocate_array(T = u64, count = 65536).made else {
        .None { exit(status = 1) }
    };
    memory.deallocate_array(at = left);    // 9G more than at 4 cells
    close_heap();
    exit(status = 0)
};
```

## With no program

Each was tried once and no program reaches it.

- F2. The writers of a field and of a call (`checked.rs`,
  `field_written`; `called.rs`, `call_written`) take the part as a
  function, which they run after they announce the subject, as the
  walk does and as `moved_through` did
  (`tokens/moves_in_a_tracked_function.lus`). A writer of a field
  that reads its field in the part's type is `field_found_written`.
  The callers that still give a part written before are a member
  (`names.rs`), a role mentioned before holes are fitted, the bytes of
  a string (`literals.rs`) and a result bound in front
  (`operation.rs`): none is a local held `ghost`. Tried, before the fix
  and after, with the same answers: a call of a field of a record in a
  tracked function, and `mutable p.a = 5` and `mutable n.inner.b = 7`
  there, which read the other fields along the path (`records.rs`,
  `read_along`). No program reaches the shape.
- F5. `merged` (`addresses.rs`) takes `natural_sum` as offered: where the
  run plays none, two offsets stay two steps, where the law of two offsets
  needs the role. To say LUS1004 it needs a place, and it reads an
  address with no node in hand: its 25 callers, through
  `addresses::read` and `read_again`, are moves of `luminus_checker_tokens`,
  two of them in `waiting.rs`. A cut already says LUS1004 at its node
  where no `natural_sum` is played (`sliced.rs`, `range_end`), so an
  offset of an offset reaches `merged` only where a program writes the
  offsets itself. Tried: a `std` with only `natural_sum` taken out, as
  `without_role` (`command.rs`) makes one, and `x: u8 = 1;` over it. It
  is accepted, after 720G instructions: with no role a sum is read by
  its definition, one `.Successor` at a time, a turn of the reader's
  loop for each (`polynomials.rs`, `read_layered`). The other reads are closed: the fuel, a
  proof of bytes, the contradiction, a default branch's hypothesis and
  the entry of `main` say LUS1004 (`command.rs`, `a_measure_needs_the_fuel`
  and the three after it). `ToBytes` and `Full` are read by the head of
  the goal itself, so a run that plays neither has no such goal.

## The structure, where no program fails

### G1. The marks of an attempt still written by hand

Every attempt is a bracket (`luminus_rules_typing`, `layer.rs`), and each
part of the state marks itself (`Part`). Two marks are still written by
hand.

**`ConversionKept::mark` names its fields by reading them.** `mark`,
`keep` and `back` (`kept.rs`) read `self.comparisons`, `self.walking`
and the facts about levels; they do not destructure `self`, so a field
added to `ConversionKept` builds with no word on how it comes back.
`TypingKept` and `mark_whole` destructure, and `parts!` names every
field. The two copied whole are not parts of an attempt at all: they
are the stacks of the walks and comparisons in work (`rows_in_work`,
`matches_in_work`, `calls_in_work`; `inside`, `chosen`, `made`, `any`),
which a walk pushes and pops itself. Measured over the quick run with
a probe at each mark and each take-back: 159,745 marks, each copying
256 bytes, the two structures' own size, and no allocation, since every
stack is empty at every mark; at 73,416 take-backs no stack stood below
or past its mark and no scalar of the two differed. The copy restores
nothing, and by the code it cannot: the walks cut their stacks back to
the length they found (`walk.rs`, `read_former`, `each_field`), and the
comparison machine, whose rows are pushed in one step and popped in a
later one, cuts them back where its run ends refused (`machine.rs`,
`run`). Each is a bracket written by hand, which the copy at a mark
duplicates.

**`Judged` is a mark across code of whoever drives the rules.** It holds
the `Stood` of the end of a block while the checker reads what was
refused (`Reads`), and takes it back before the block is frozen
(`ends.rs`). The rules run the driver's code inside a bracket everywhere
else (`compiler/CLAUDE.md`); here the bracket is two calls the driver
makes in order.

**The type.** Two changes, each closing a shape that can be forgotten:

- A stack of work in progress is a `Nesting<T>` of `luminus_structures`,
  whose one way in is a bracket, `within(value, |nesting| ...)`, that
  pops on every path; a stack whose push and pop are steps of one
  machine is opened by the machine's run, `Nesting::run`, which takes
  its length and cuts back to it on every path, as `run` does by hand. A `Nesting` is no
  `Part`: what an attempt opens inside it is closed by its own
  brackets, so the mark records nothing for it. `ConversionKept` then
  holds parts only, and is written by `parts!` with the region's
  answers as one part (`ValuesBeside`), the facts about levels and
  their count as another, and the externals as a part that does not
  change; a field added is a part by its type or does not build.
- `Judged` becomes the closure of `Check::block_ends`: the rules mark,
  run the judgments, hand the driver a `Reads` to say what was refused,
  take the mark back and admit or give up, in one function. The driver
  never holds a mark.

**Lengths against copies.** Marking the seven stacks by length is 56
bytes a mark against 256 copied now, with no allocation either way in
the quick run: 9 MB against 41 MB over the run, nothing next to its
work. The cost does not decide it; the structure does. A length mark at
each attempt is a third copy of what the walks' brackets already do,
and still a mark written by hand.

**Recommended.** The `Nesting` brackets with `ConversionKept` written by
`parts!`, and `Judged` as the closure of `block_ends`: then a part of an
attempt is named by its type and a stack of work closes where it opens,
so neither can be forgotten. Not a length mark alone: it keeps the hand-
written mark and fixes a cost the run does not show.

### G2. The layers of the rules after the ports to parts and views

The check holds the parts of the rules side by side, each concept a part
and a view (`compiler/architecture.md`, Who runs the rules). What stays:

- The views of typing and of the writer borrow every part of the check,
  so a function of either reaches all of them. About 120 of typing's
  methods reach no part of the count or of typing; which form a concept
  of their own is the split of typing (step 4 of
  `scratchpad/structure/plan.md`).
- The walk's own state is parts beside the checker's. Many functions
  still take the walk's root (`walk/root.rs`, `Walking`) or the tokens'
  view: a function that recurses into the walk, one that hands one of the
  walk's functions on as a value, a setting defined over the root, and
  their callers.
- The replay blames a place of its own (`Replay::blamed`), which five
  places of the analyses set and leave for the faults after them that say
  no place. `replay.rs` is 2,307 lines.
- The checking of the laws a member states (`arithmetic/stated_laws.rs`,
  985 lines) sits above conversion's knot and could leave conversion for
  a crate of its own, as the layout did.

### G3. What an order of the work still reaches

Two things let an answer follow the order of the work, and nothing
refuses the next instance of either.

**A reader that may say "no" of an unknown.** It carries a mark of
`as_it_stands` with its reason: 52 marks of items (36 of the rules, 16
of the checker) and 146 of modules (`tidy/src/counts.rs`). The 33 that a
program reached were read against the text
(`scratchpad/structure/designs/unrefused.md`, 4). One was false and was
fixed; 23 hold; 9 are argued, with no program found either way. So no
program shows one today. Nothing refuses the next one written but the
reason its mark must give.

A kept answer can follow the order through such a reader. An unknown met
is noted where evaluation gives it back (`readings.rs`, `met`). A waiting
answer hangs on it; a stable one does not ("The unknowns it met do not
bound it", `answers.rs`). A stable answer read past a "no" of an unknown
would outlive the solution that makes it "yes".

The structure: the door gives three answers, not two. `as_it_stands` of
an unknown gives `Waits(unknown)`, and a reader turns it into "no" only
with a witness that no solution can change it. The witnesses are the
reasons the 23 that hold give: the end of the definition, where no
unknown is open; an unknown of an older scope, which holds no variable
of this one (syntax.md, Refinement); and the receiver that waits itself,
which takes the `Waits` as it is. A "no" with no witness cannot be
written, and the door notes each `Waits` it gives in the readings, so a
memo of either kind hangs on it. That last part is `readings.rs`, which
another session holds.

**The forms whose events the text orders and that have no row.** A walk
that reads in another order than the text is refused for two orders,
the scrutinee's statement before the rows and the result of a call
before its entries (`luminus_checker_state`, `events.rs`, under the
plain tuning). Four forms have none: a label or a loop (its entry, its
ends, the meeting read), a binding (the value, then the names in binding
order), a role's body (given, then checked) and a refutation (its end,
then logged). Each is one function of the walk, written in the text's
order since `designs/order.md`, and no program was found that reads them
otherwise. A net would find the next one only under its tuning, and
only for the orders written in its table.

The structure: an order inside one form is a type. The event that comes
first gives a value that only it makes, and the event after takes it.
The table of `events.rs` stays for the orders across crates, the result
a call meets (`luminus_checker_tokens`) and its entries
(`luminus_checker`), where no value is handed from one to the other.

- A role's body: built. The role owed of a definition declared ahead
  (`roles.rs`, `RoleOwed::Defined`) holds a `Given`, which the end of
  the walk of the body alone makes (`definition.rs`, `define_ahead`;
  `types.rs`, `type_definition`).
- A binding: its value is a type already. The name is bound from the
  `Typed` its walk gave (`binding.rs`, `bind_with`), which only the
  rules make. The names a part writes, in binding order, are the loops'
  (`writes.rs`, `written_locals`).
- A label's ends before its meeting (`EndsRead`) and a refutation ended
  before it is logged (`RefutationEnded`) are in the meetings, which
  another session holds.

**The door of three answers is not built**, for a reason of the design.
A "no" with no witness cannot be written only where the "no" is a value
that one function makes. A reader answers a `bool` or an `Option`, and
`Waits(_) => false` is as easy to write as `Unknown(_) => false` is now:
no type refuses an arm that drops what it matched. Where the "no" is a
value of its own, its maker already reads the unknowns met, as
`different_after` makes "apart" and `Failure::refuted` a refutation. So
the witness belongs to the maker of each kind of "no", reader by reader,
and the door itself stays a table the tidy reads. Which kinds of "no" the
nine argued marks give was not read.
