# Failing programs

What the compiler says otherwise than `language/` at `6828d7efd`. Every
program below was run there, with
`compiler/target/debug/luminus check --root std=library PATH`, and the
meetings with the net, `pairs=all`. Git keeps what was closed.

The quick run passes: `programs: 921 programs, 0 failed, 0 owed`. `OWED`
is empty, and so is `tests/meetings/waits.txt`. What fails is in two
places: the closing run (E1 under the plain tuning), and the small
programs below, which no test holds.

"Read" means the function named was read and the claim follows from it.
"Probed" means small programs were run to narrow it. "Not read" means
only the error is known. A size counts the files and the lines a fix
would touch, a guess from the reading, not a fix tried.

| # | What | Today | Cause | Size | Difficulty | Matters for |
|---|---|---|---|---|---|---|
| B20 | A loop bound with no type whose value nothing reads, carrying a token | LUS4018 at the token after it | probed: the token comes back where the loop's result is opened, and nothing opens it | unknown | needs reading | neither |
| B21 | A part of the equality of two types of one shape, past a binder whose two types differ as written | LUS9003 at `writes.rs:512` where the part is bound | read: the binder is cast with no proof (`equality.rs`, `give_cast`); the parts are a tuple whose later part does not see the earlier | `equality.rs`, `telescope.rs`, the rows of parts | needs a design | neither |
| B22 | The cast of a field of a row of two sides, quoted as the solution of an unknown | LUS2002 of the unknown | read: the quote writes it in the scope now only (`quote.rs`, `cast_of_row`), since its premises are asked of the family evaluated there | `quote.rs`, `writes.rs` | needs a design | neither |
| B23 | A loop whose invariants hold two tokens | LUS3002 at the loop, "the content `_` is asked", of the second token | probed: one token as an invariant and the other carried passes; two fail at the entry, the content given or found, the token written or found | unknown | needs reading | the benchmarks of B.13: every loop that writes two blocks |
| B24 | A constructor of a token whose binder left out is a cell's address, rebuilt after the cell's access is cut by field | LUS4018 at the constructor, "no token in scope answers `_`" | probed: with the address written, `p = p`, it passes; the search asks the token before unification with the expected type finds the address | unknown | needs reading | `bench/trees.lus` writes `p = p` |
| B3 | R: a record opened into names before a loop that reads it whole | LUS4018, the same | read: `loops/handed.rs`, `handed_locals` | 2 files, about 100 lines | needs a design | neither |
| B6 | A token at a range whose count is the one asked only by arithmetic | LUS4001 after a cut, LUS4008 with none | decided equality built (a call cast along a position its result reads); the search not: the type asked holds the content at the other count, and a cut piece's content escapes from the proof of the whole type | `address.rs`, `sliced.rs`, `proof_casts.rs` | needs a design of the search's cast (in the entry) | neither |
| B9 | A turn that ticks a log of the program's own monoid, then `spend` | LUS2001, the same | read in part: `log_entries.rs`, `as_join` | 2 or 3 files, unknown | needs a design | a cache: one term, two values by when it was evaluated |
| C5 | A value whose type waits, a token in scope at its meeting, and a later statement that asks the token | LUS4018 there, where the text says LUS2025 or LUS2002 of the value first | probed: the token waits at the meeting of the value until its type is known | unknown | needs reading | neither |
| C6 | A `match` on a comparison of numbers with no type, in a statement of a loop's body | LUS9003, "this reads what is not known yet", where the text says LUS2002 or accepts | probed: the wait on the numbers' type passes the end of the statement inside the loop to the statement around the loop | unknown | needs reading | neither |
| C7 | A request in a loop's body that asks the index at a log as it was at the entry, where a call of the loop adds to the log | LUS2001 at the call that adds | read: the end of the request's statement keeps the part (`kept_where_requests_wait`); a request left to wait breaks the reading of the next call's path (probed) | 3 files or more | needs a design | neither |
| D1 | `Gate(k)`, a type empty only by cases | LUS4023 | read: rule 5 of `g` waits on the entry `n` of `stop`, which only the last step of unification fixes; the meeting reads a rule 5 that waits as "reached" (`meeting.rs`, `ended_since`) | `meeting.rs`, `decision.rs` | the meeting's decision must wait on an end's reach, inside the decision; pressing the unknown at the end was built and refused other programs | neither |
| D4 | A shell that crosses a meeting, its `taken` naming a token that crosses before it | LUS4018 at the mend after it | the text decided (syntax.md, Where paths meet, Parts that differ): the part is the token as it leaves, what leaves a telescope | `crossing.rs` and `decision.rs`, the tuple of the meeting a telescope over what crosses | needs a design | neither |
| E1 | `examples/lanes.lus` and `examples/tagged.lus` under the plain tuning | LUS9002, the budget `steps` | measured: the plain path spends 626M steps on one definition of `tagged.lus`, 14.3M as written; `lanes.lus` 277 passes `space` too | the runner's rule, `runner/mod.rs` | designed in the entry: B, the count is the work done and a tuning is checked to its answer | a cache: a budget passed depends on the work a shortcut saves |
| E2 | `an_address_moved_back...` decides again a goal a hole proved before | 7.09G as written | read: four of five holes of the law decided twice; the first repetition, a call that computes nothing read again, is removed | the driver and `SearchKept` | designed in the entry | a cache, as E1 |
| E3 | A part asked of several pieces, compared by `q <= p` | `arc.lus` 39.2G | read: a goal that fails runs its whole tree of cases; the certificate of the other side, at hand, may not end it | none: the tree is the one the text asks | read and left; each comparison is asked four times at its node, not read | neither |
| F1 | U11: moves taken up that wait again inside their place | no program | read | unknown | needs a design | neither |
| F2 | X: writers that announced the subject after the part | no program, before the fix or after | read | done | fixed at each writer | neither |
| F3 | D: a call judged at its site that names a binder the goal opens | no program | read | unknown | needs a design | neither |
| F5 | `merged` reads `natural_sum` as offered | no program | read | small | a run without the role grows unbounded first | neither |
| F6 | A request written after a call whose callee waits | LUS4020 where the text accepts; LUS9003 where it says LUS4018 | read and probed: a step that waits claims nothing, so a later search reads none of its uses (`path_index.rs`) | `waiting.rs`, `steps.rs`, the replay's `certify` | designed in the entry | a cache: the order of the log |
| G1 | The marks of an attempt still written by hand | no program fails | read | unknown | needs a design | neither |
| G2 | The layers of the rules after the ports | no program fails | read | unknown | needs a design | neither |
| G3 | What an order of the work still reaches | no program fails | read: no program found; nothing refuses the next reader or the next order | the door `as_it_stands`, `Readings`, the walk of 4 forms | designed in the entry | a cache: an answer read "no" of an unknown |

## Refused where the text accepts

### B3. R: a record opened into names before a loop that reads it whole

LUS4018 at the loop. The loop is handed the record's names and the record
too, by name, as a binder of its type, so the entry gives a token twice.
The body would read the record as the constructor of the loop's binders
for its names, which nothing writes (`loops/handed.rs`, `handed_locals`
hands a local whose type names one handed, not one whose value does).
The entry opens no local the body names (`loops/entry.rs`,
`opened_at_entry`), for this.

```
(Pointer, Access) = std.memory;
Half = (values: Pointer(Array(u64, 4)), items: List(u64) = _, long: length(items) == 4 = _, read: Access(values, items) = _);
sum_half = function (state: Half) -> Option((total: u64, state: Half)) {
    (values) = state;
    meeting: Option((total: u64, state: Half)) = loop meeting_loop {   // LUS4018
        meeting_loop.break(.Some(value = (total = 0, state = state)))
    };
    meeting
};
```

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

### B9. A turn that ticks a log of the program's own monoid, then `spend`

LUS2001 at the call of the loop, "a log only grows: the index
`add(add(add(count, _(counted✝, _)), .More(.Nought)), _.spent)` does not
hold `count`", where syntax.md, Where paths meet, Logs, accepts it. Read
in part: `as_join` (`log_entries.rs`) makes `add(a, s)` again over its
arguments, which does not convert with the index though both print the
same: one term, two values by when and where it was evaluated, the
binding of the result opening to a projection of a call of an `external`,
no piece of a variable (the class of the defect fixed for an unknown,
`luminus_values`, `evaluate.rs`, `waits_by_its_list`).

The program is `tests/loops/log_of_its_own_in_a_loop.lus` with this
declaration beside `tick`, and `spend();` in place of the second `tick();`:

```
external spend: function (count: Count = _, tally: Tally(count) = _)
    -> (spent: Count, tally: Tally(add(count, spent)));
```

### B20. A loop bound with no type, whose value nothing reads

values.md, `loop`, Exits: "With none expected it is an unknown made
outside the loop", which what follows may fix. Where nothing reads the
value, the token the loop carries does not come back: LUS4018 at the
token after it, at the top of a body as in a block or a loop. Where what
follows reads the value, it passes
(`tests/loops/a_loop_bound_with_no_type_in_a_block.lus`). Probed: the
token comes back where the loop's result is opened, and here nothing
opens it.

```
(Pointer, Access) = std.memory;
top = function (at: Pointer(u64), v: ghost u64, whole: Access(at, v)) -> (whole: Access(at, v)) {
    x = loop inner { inner.break(.()) };
    (whole = _)   // LUS4018
};
```

### B21. A part of two types of one shape past a binder cast

theory.md, Equality: the part of a later binder is under the binders
before it, `function (x: A) -> Equal(B(x), B'(cast(A, A', _, x)))`, and
the cast says its proof (Cast: only the checker writes it). The
compiler casts the binder with no proof (`equality.rs`, `give_cast`):
the parts are a tuple of types made each alone (`RowNode::Fields`), so
the part of `b` does not see the part of `a`, whose value applied to the
binders before it is the proof. Where the part is bound, the writer
reads its type back and meets the cast it cannot write: LUS9003. Where
it is only given on, nothing writes it and the program passes. The
design: the parts a telescope, each over the parts before it, as the
row of two sides is (`RowNode::Sides`), the cast of a binder along the
part of that binder.

```
shaped = function (A: Type, B: Type, P: function (a: A) -> Type, Q: function (b: B) -> Type,
    same: Equal((a: A, b: P(a)), (a: B, b: Q(a))), x: A) -> Unit {
    (first, second) = same;
    kept = second(x);   // LUS9003, writes.rs:512
    .()
};
```

### B22. The cast of a field of a row, quoted as a solution

The equality of two tuples written out gives, past the first field, the
`Equal` of the left field cast and the right field. Given where an
unknown takes its side, the unknown is solved to the cast (Application,
Unification). The quote writes that cast with `ap` of a family it makes,
and asks the premises of `ap` and `cast` of the family evaluated in the
scope now (`quote.rs`, `cast_of_row`). In the scope of an unknown it
cannot evaluate it, and the cast escapes: LUS2002. Bound with no
unknown, `held = v`, it passes. The design: the premises asked of values
that do not hang on the scope the term is written in, or the
environment of the unknown's scope to evaluate the family in.

```
look = function (T: Type = _, a: T = _, b: T = _, p: Equal(a, b)) -> Unit { .() };
solved = function (P: function (n: Natural) -> Type, r: Natural, m: Natural, x: P(r), y: P(m),
    w: Equal(T = (k: Natural, v: P(k)), (k = r, v = x), (k = m, v = y))) -> Unit {
    (k, v) = w;
    look(p = v)   // LUS2002, `a`
};
```

### B23. A loop whose invariants hold two tokens

values.md, `loop`, Invariants: "At the entry and at every call, an
invariant left out is found as a binder with `= _` is, a token by the
search". With two tokens among the invariants the search fails at the
entry, for the second: LUS3002, "the content `_` is asked, and `rb` at
that address holds `Content.Initialized(y)`". Probed: the same with each
content given at the entry (`xs: ghost u32 = x`), with each token
written `= _`, and with arrays for scalars. With `rb` the one invariant
and `ra` carried, it passes. A loop that writes two blocks, as most of
the benchmarks of B.13 do, cannot be written.

```
(Pointer, Access) = std.memory;

two = function (
    count: u64,
    a: Pointer(u32),
    x: ghost u32,
    ra: Access(a, x) = _,
    b: Pointer(u64),
    y: ghost u64,
    rb: Access(b, y) = _,
) -> (xs: ghost u32 = _, ra: Access(a, xs) = _, ys: ghost u64 = _, rb: Access(b, ys) = _) {
    r: u64 = 0;
    loop turns (     // LUS3002
        xs: ghost u32,
        ra: Access(a, xs),
        ys: ghost u64,
        rb: Access(b, ys),
    ) {
        .Yes = r < 10 else { .No { turns.break() } };
        mutable r = r + 1;
        turns()
    }
};
```

### B24. A token's constructor rebuilt after a cut by field

syntax.md, Application, What is left out: "Any other binder left out is
found by unification with the arguments, the found tokens and the
expected type". After `.Some(value = p) = o`, `o` is `.Some(value = p)`
in the whole context (Refinement), so the expected type `Is(o)` gives
`p`. The access of `p` was cut by `p.a`, and the search asks
`Access(_, ...)` before the address is found: LUS4018. With
`.Held(p = p)` it passes, and with no read of `p.a` it passes too.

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
    .Some(value = p) = o else { .None { (value = 0, is) } };
    .Held = is;
    value = p.a;
    (value, is = .Held)                // LUS4018
};
```

## Where the text decided and the compiler does not follow

### C5. A value whose type waits, and a token asked after it

The text refuses each program below for its value, and the compiler says
LUS4018 at the statement after it instead. A block written as a statement
that ends in `.()`: syntax.md, Constructors, "`.Some` with no type around
it is LUS2025, and so is `.(a, b)`", and a statement `e;` expects nothing
(syntax.md, Blocks). A loop bound with no type whose exit gives `.()` or
`5`: LUS2025, or LUS2002 for the number. Alone, each says that code. A
token in scope where the value's paths meet waits there until the value's
type is known (syntax.md, Where paths meet: it leaves "as a token of the
scope outside ... or in the value"), and the search of the next statement
finds none. Probed, not read.

```
(Pointer, Access, at_offset) = std.memory;
external consume: function (k: Natural = _, at: ghost Pointer(Array(u64, k)), c: ghost Array(u64, k) = _, held: Access(at, c) = _) -> Unit;
after_one = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, inside: i < n,
    c: ghost Array(u64, truncated_difference(n, i)),
    tail: Access(at_offset(at, i, count = truncated_difference(n, i)), c)) -> Unit {
    {
        consume(at = at_offset(at, i, count = 1));
        .()   // LUS2025 by the text
    };
    consume(at = at_offset(at, .Successor(i), count = truncated_difference(truncated_difference(n, i), 1)));   // LUS4018
    .()
};
```

### C6. A `match` on a comparison of numbers with no type, given to a `break`

LUS9003, "this reads what is not known yet, and the compiler did not
wait for it". Probed: the `match` given to the `break`, or bound by a
statement of the loop's body and the name given, says it alike; at the
top of a body or in a block the same `match` passes, and with an operand
of a known type it passes in the loop too. So the wait on the type of
the numbers passes the end of its statement inside the loop's body, and
reaches the door of the statement around the loop, which keeps no wait
(`blame.rs`, `wait_said`).

```
(Pointer, Access) = std.memory;
kept = function (at: Pointer(u64), v: ghost u64, whole: Access(at, v)) -> (whole: Access(at, v)) {
    u: Unit = loop outer { outer.break(match 1 < 2 { .Yes { .() } .No { .() } }) };   // LUS9003
    (whole = _)
};
```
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
### D1. A type empty only by cases

LUS4023 at the meeting, where the path that called `stop` holds `g:
Gate(k)`, and `Gate(k)` is `Exited` for every `k`. theory.md, Rules,
rule 5, reads a `match` that waits on any variable over every value of
it, so `Gate(k)` has no constructor that can be built and the path has
ended. `built.rs` answers so: `Never`, each arm `Never` joined by
`across`.

**Why the meeting does not see it.** The binder `g` is entered as a
hypothesis (`unify.rs`, `entered_scope`) while its type is still
`Gate(n)`, with `n` the entry of `stop` left out. `n` is fixed by
`Sized(add(n, 2))` against `Sized(add(k, 2))`: two stuck applications of
one defined function whose arguments differ, which syntax.md, Unification,
unifies only "as a last step". So rule 5 of `g` waits on `n`, the binder
is stuck (`stuck_on`) and no hypothesis meanwhile, and the end's reading
(`meeting.rs`, `reached` and `ended_since`, through `never_built_here`)
answers "reached". With `n = k` written the program is accepted.

**Tried.** The reading of an end made a step that waits where rule 5 of
a binder in scope waits, pressed where paths meet (`stages.rs`,
`pressed`): the entry's program is accepted, and seven programs of the
quick run change. A press runs the stages, so where the unknown is one no
press there fixes (`Kept` of a lambda's environment, the result of an
inner `match`) it says LUS2002, and elsewhere it decides earlier what the
search found later (`loops/address_and_part.lus` loses its LUS4008,
`tokens/a_search_apart_from_a_part_that_failed.lus` its LUS4018).

**What the text asks.** "What reads an unknown not fixed yet waits for
it, and is read once it is fixed, as where it stands" (syntax.md,
Unification): the end's reach waits on `n`, and the meeting's decision,
which needs every end's reach, waits with it. That is a decision that
waits (`decision.rs`), inside the work on the meetings.

**What is there, and what is not.** An end can wait already: `met`
keeps it as a step (`Step::Leaves`) where a request on its path waits on
a part of a loop's head, and reads it where it stood once that is
decided; there the head is decided before the meeting, so the step is
taken up before `decide`. Here `n` is fixed only by the last step of
unification, later than the part's walk, and `decide` runs at once after
it (`writes.rs`, `writing_part`; `join_point.rs`, `loop_`), as does the
statement in front that opens the tuple (`opened`). So the end that
waits needs a meeting whose decision is a step that waits on what its
ends wait on, and a statement reserved in front for the tuple, written
once it is decided (`in_front.rs`, `reserved_local`). The hypotheses
mark a binder stuck where rule 5 of it waits (`unify.rs`, `stuck_on`),
but keep no unknown for that reading alone: the end needs it.

```
(Effects, Event, puts, Exited, exit) = std.effects;
Sized = type (size: Natural) { Make };
add = function (a: Natural, b: Natural) -> Natural {
    match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
};
Gate = function (n: Natural) -> Type { match n { .Zero { Exited } .Successor(p) { Exited } } };
external stop: function (n: Natural = _, sized: Sized(add(n, 2)), done: List(Event) = _, effects: Effects(done)) -> Gate(n);
keep = function (n: Natural, g: Gate(n)) -> Unit { match n { .Zero { match g { } } .Successor(p) { match g { } } } };
ends = function (word: u32, k: Natural, sized: Sized(add(k, 2)), done: List(Event) = _, effects: Effects(done)) -> (effects: Effects(_) = _) {
    match word == 7 {
        .Yes { }
        .No { g = stop(sized = sized); keep(n = k, g = g); }   // LUS4023
    };
    puts(text = "done");
};
```

### D4. A shell that crosses a meeting, its `taken` naming a token that crosses before it

LUS4018 at `(whole = _)`. Both branches cut the access, and the three
pieces cross the meeting. The shell's `taken` is `[.(key)]` on each
path, the `key` of that path, a local of the `match`, so the meeting
opens it (`crossing.rs`, `names_inside`), an erased value each path
gives, and the mend after finds no token named in it. The text opens it:
"The parts of a token's type that differ between the paths are opened"
(syntax.md, Where paths meet), and on each path the part names that
path's token. The text now says that a part which is, at every end, the
token that leaves there in one place is that token as it leaves, the
tuple of the meeting a telescope as the binders a call finds are. Then
`crossing.rs` writes the part as the field before it, and `decision.rs`
gives it at each end. A loop's
exits meet so too: a shell carried through a loop and mended after it
is refused the same way, and mended at the exit inside the loop it
passes.

```
(Pointer, Access, Shell) = std.memory;
external Key: tracked Type;
#[instance]
external no_mask_of_key: NoMask(Key);
Locked = type { (count: u64, key: Key) };
external cut: function (at: ghost Pointer(Locked), v: ghost Locked, whole: Access(at, v))
    -> (count: Access(at.count.pointer, v.count), key: Key, shell: Shell(at, v, taken = [.(key)]));
branched = function (flag: Bool, at: Pointer(Locked), v: ghost Locked, whole: Access(at, v))
    -> (whole: Access(at, v)) {
    match flag {
        .Yes { cut(at = at, v = v, whole = _); }
        .No { cut(at = at, v = v, whole = _); }
    };
    (whole = _)   // LUS4018
};
```

### F6. A request written after a call whose callee waits

A call whose callee's type waits on an unknown is a step that waits
(`steps.rs`, `postpone`). It is taken up where it stands once the
unknown is fixed, and its requests are searched at its mark
(`path_index.rs`, `StandingAt`). It claims nothing until then: a claim
is made by a request that waits (`waiting.rs`, `kept_and_claimed`), and
this call has no request yet. So a later request reads none of the uses
the call will make, and takes a token the call will take. When the call
is taken up, the later use stands after its mark, and the call takes
the token again. The text answers in the order written: "So the
requests at one token are answered in the order they are written"
(tokens.md, A request that waits). The answer follows the order of the
work.

```
external F: function (n: Natural) -> free Type;
external Tok: function (T: Type) -> tracked Type;
Tag = type (n: Natural) { Make };
Runner = tracked function (t: Tok(F(1)) = _) -> Unit;
Pick = function (n: Natural) -> Type { match n { .Zero { Unit } .Successor(p) { Runner } } };
external make: function (n: Natural) -> (f: Pick(n), tag: Tag(n));
external seen: function (n: Natural, tag: Tag(n));
external take: tracked function (n: Natural = _, t: Tok(F(n)) = _) -> Unit;
in_order = tracked function (a: Tok(F(1)), b: Tok(F(2))) -> (x: u8) {
    (f = g, tag = t) = make(n = _);
    g();                    // takes `a` once `seen` fixes `?n`
    take();                 // LUS4020 of `a` and `b`; `b` alone in the text
    seen(n = 1, tag = t);
    (x = 0)
};
only = tracked function (a: Tok(F(1))) -> (x: u8) {
    (f = g, tag = t) = make(n = _);
    g();                    // LUS9003, NewValueInsideExpression
    take(n = 1);            // LUS4018 in the text, as with `n = 1` above
    seen(n = 1, tag = t);
    (x = 0)
};
```

With `make(n = 1)` both say what the text says. `g()` alone, with no
request after it, is accepted.

**Why the replay does not catch it.** An answer of the index is checked
at the stamp it was given at, counting the uses logged by then
(`paths/questions.rs`, The certificate). That is the order of the work
again: the call's uses were logged after the stamp. In `only` the
double use reaches the rules, which refuse the term the call writes.

**The structure.** A part walked later stands in the order of the text
from its mark, so a mark is made only with a claim. `Later` is made by
the function that claims for it, and a step that waits claims whatever
its requests may come to, as a request whose type is not known does.
The claim ends when the part is walked: `Later` is taken by value by the
walk that ends it (`Check::later` and its walk), so a mark with no claim
cannot be written. A later request that the claim could answer presses
it, and waits where it still holds (`claims_wait`, `pressed`), as it does
for a request today. The certificate is read in placement order: the
replay counts the uses that stand before the answer's point in the
finished statement, and a difference is the fault at the request that
asked. Then a kept answer of the index cannot depend on what was walked
first. The text now answers it (tokens.md, A request that waits).

**Built, and stopped by the rules.** The claim of a call whose callee's
type is not known, taken back as its walk is taken up, and the
claim not held inside its own walk, give `in_order` its `b` alone. But
the walk of the call taken up after a later statement fails, with no
request at all:

```
external F: function (n: Natural) -> free Type;
external Tok: function (T: Type) -> tracked Type;
Tag = type (n: Natural) { Make };
Runner = tracked function (t: Tok(F(1)) = _) -> Unit;
Pick = function (n: Natural) -> Type { match n { .Zero { Unit } .Successor(p) { Runner } } };
external make: function (n: Natural) -> (f: Pick(n), tag: Tag(n));
external seen: function (n: Natural, tag: Tag(n));
external tick: tracked function () -> Unit;
v3 = tracked function (a: Tok(F(1))) -> (x: u8) {
    (f = g, tag = t) = make(n = _);
    g();
    tick();
    seen(n = 1, tag = t);
    (x = 0)
};
```

is LUS9003, `NewValueInsideExpression`, at `g();`. The walk taken up
(`luminus_rules_typing`, `brackets.rs`, `resume_begins`) does not bring
the count's number of new values back to its mark, so `names_its_value`
(`luminus_rules_use_count`, `log/rules.rs`) compares the subject's
number, 0, with the 1 that `tick();` raised. The claim is on the local
branch `f6-wip` of the session that built it, not on `main`.

## Costs and budgets

Instructions are counted with `/usr/bin/time -l`; the base of the
library, a file of one line, is 27.3G.

### E1. Two examples pass the budget `steps` under the plain tuning

`net=programs tunings=all examples/lanes examples/tagged`: both say
LUS9002, the budget `steps`, with no shortcut, no collection and the
smallest stacks, the events of each form read against the text
(`lanes.lus` 277, `tagged.lus` 55), and pass under every other tuning.
So the closing run fails on them. The budget is 2^28 steps a
definition. As written, the costliest definition of the two spends
14.3M steps. Under the plain tuning, with the budget raised to 2^36,
the costliest of `tagged.lus` spends 626M, 44 times that and 2.3 times
the budget, and `lanes.lus` 277 passes the budget `space` before it
ends: its plain path holds more than the default bytes as well. The
shortcuts carry the count.

The question comes before any cache: a step a kept answer saves is a
step not counted, so a definition can check within the budget with
the answer kept and pass it with the answer found again. errors.md,
Limits: "No answer depends on a budget", and a memo may save work and
never change an answer.

**How Lean holds it.** A heartbeat is a thousand small allocations,
counted per command (`CoreM.lean`, `maxHeartbeats`, `initHeartbeats`,
`checkMaxHeartbeats`); the kernel counts its own per declaration
(`environment.cpp`, `lean_add_decl`, `scope_max_heartbeat`). Its
caches, of `whnf`, `inferType`, `isDefEq`, instances and unfoldings
(`Meta/Basic.lean`, `Cache`), live in the state of the one command,
start empty and are emptied where the environment changes: the count
follows the work the caches leave, which is the same at every run of
the command, since the caches are always on and nothing turns them
off. What Lean charges is what crosses that boundary: a result reused
from an earlier run adds back the heartbeats it cost
(`withRestoreOrSaveFull`, `passedHeartbeats`, "the state after
running is identical in both runs"), and a task forked off starts
from the heartbeats its parent spent, "such that forking off an
action doesn't suddenly allow it to succeed from a lower heartbeat
count". So a timeout is a function of the command, never of what was
reused or of the thread it ran on; within the command the caches are
part of the algorithm that is counted.

**A. A kept answer charged what it cost.** Each kept answer holds the
steps of its making, those it spent and those charged inside it, and
reading it again spends them: one `u64` an answer and one addition
where it is given again. The count is then that of the path with
nothing kept, whatever was kept. Costs:

- It holds only for the answers kept. The other shortcuts are no
  answers kept: one value for a mention, one suspension for a term,
  numbers computed in binary. For the count to be that of the plain
  path each must charge what it saved, and the binary sum of two
  64-bit numbers saves 2^64 steps of `.Successor`. A count that charges
  some shortcuts and not others is the plain path of none.
- The default must cover the plain count of every definition of the
  library and the examples: 626M for `tagged.lus`, and more for
  `lanes.lus` 277, which the measure did not reach, so 2^30 or more in
  place of 2^28. A definition whose sharing makes its work linear and
  its plain path exponential is LUS9002 at every default, where it
  checks in a moment: that refuses programs the theory allows, which
  come first.
- A loop that never ends spends steps it really takes up to the raised
  default before LUS9002: four times or more the work it spends now.

**B. The count is the work done, and a tuning is checked to its
answer.** The budget counts the steps taken, as now. Within one
check what is kept is a function of the program and of the tuning,
so the count is the same at every run, as Lean's within a command.
LUS9002 is no answer but that the check stopped: the net that compares
tunings already takes a budget passed under a smaller bound as no
answer (`runner/mod.rs`, `tuning_holds`), and so takes it under the
plain tuning, checking the definition again under that tuning with the
budget raised until it answers, and comparing that answer. Nothing
kept crosses a check now: a check empties the region it is handed
(`State::new`). Whatever comes to cross one (a block's answers on the
disk, an answer an editor reuses) is charged the steps it cost when it
was made, as Lean's `passedHeartbeats`: then a check counts the same
cold or warm. Costs: the runner's rule; the closing run spends the
plain path's real work on the two examples, about 160 s of one thread
for `lanes.lus`, and its bytes past the budget `space`, which is raised
with the steps; one `u64` on
what crosses a check, when something does.

**C. A budget no shortcut moves.** Count what every tuning does alike,
the unfoldings of a definition or the forms checked, in place of the
steps. Costs: every shortcut saves steps inside an unfolding, so a
loop inside one is bounded by no count, and a second budget of steps
is still needed to end it: the question comes back with it.

**Recommended: B.** A count of the steps taken is the count a user
pays, and charging what a shortcut saved bounds the plain path, which
the shortcuts exist to avoid and which is exponential where sharing is
not. Lean counts the same way for the same reason, and charges only
what crosses from another run: so should we, where an answer first
crosses a check.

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

## With no program

Each was tried once and no program reaches it.

- F1. Moves taken up that wait again inside their place for another
  cause than a default leave the entry that stood for their value
  unsolved: the owed comparison of the entry with the raised value waits
  on the entry alone (`unify.rs`, `owed_compared`). The defaults alone
  are handled (`tokens/a_request_waits_for_each_default_it_reads.lus`).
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
- F3. A call judged at its site that names a binder the goal opens, as a
  look whose content is the parameter of a function inside a value, is
  written in the goal and judged there (`luminus_rules_writer`,
  `writes.rs`, `closed_decided`). Lean lifts such a proof whole, closed
  over the inner binder too. The checker writes no such call: those it
  writes inside a function name only locals of the site.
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
part of the state marks itself (`Part`). `Comparisons` and `Walking` are
copied whole at each mark (`ConversionKept::mark`); whether they can be
marked by their lengths is `structure/designs/close-attempts.md` §10's
experiment. One mark is no bracket: `Judged` keeps the mark of the end of
a block across what its driver reads, and takes it back before the block
is frozen; only the rules can make one (`mark_whole`), and no attempt runs
on a `Judged`.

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
