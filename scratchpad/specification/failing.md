# Failing programs

What the compiler says otherwise than `language/` at `6828d7efd`. Every
program below was run there, with
`compiler/target/debug/luminus check --root std=library PATH`, and the
meetings with the net, `pairs=all`. Git keeps what was closed.

The quick run passes: `programs: 898 programs, 0 failed, 0 owed`. `OWED`
is empty, and so is `tests/meetings/waits.txt`. What fails is in two
places: the closing run (the meetings of B1, and E1 under the plain
tuning), and the small programs below, which no test holds.

"Read" means the function named was read and the claim follows from it.
"Probed" means small programs were run to narrow it. "Not read" means
only the error is known. A size counts the files and the lines a fix
would touch, a guess from the reading, not a fix tried.

One program below is accepted where the text refuses it, A1, and it is
right at run time: the text has no proof for it.

| # | What | Today | Cause | Size | Difficulty | Matters for |
|---|---|---|---|---|---|---|
| A1 | A mend beside a token neither proved the same nor apart | accepted; the text says LUS4008 | read: `address.rs`, `by_address` reports a doubt only where nothing answers | 2 files, 100 to 200 lines | the text must decide first | neither: right at run time |
| B1 | The 20 meetings of `mend_named_by_a_field` under `through-loop` | LUS4018 in 14, LUS2002 in 6 | built on the branch `f6/parts-over-carried-values` (`8e980ec0c`), where the 20 are 0; not landed: `library/stream.lus` says LUS2001 there | 7 files, 251 lines in, 76 out, built; then a step that reads the index at a log keeps nothing for it | needs a design: the step that reads a log's index where its part is open | neither; the closing run |
| B16 | A block written as a statement, a range cut inside it | LUS4018 at the use of the rest after it | not read: with the block bound, `u: Unit = { ... };`, it passes | unknown | needs reading | neither |
| B17 | A loop given as the value of another loop's `break`, with a token around both | LUS4018 after them; LUS9003 where the two loops have one name | probed: the inner loop's result keeps the token in its field `_`, which nothing opens | 2 files, 50 to 150 lines by the reading | needs reading | neither |
| B18 | A token bound from a call's result, its part asked `<= 1` | LUS3001 at the hole | not read: the same token as a parameter passes; `token_facts.rs`, which tokens the index enters, is where to start | unknown | needs reading | neither |
| B2 | M2: an entry that waits for its type and holds a call | LUS4008; now with a program | read before: `reserve_place`, `settle_reserved` | 3 to 5 files, 200 lines or more | needs a design | a cache: the answer follows when an unknown is solved |
| B3 | R: a record opened into names before a loop that reads it whole | LUS4018, the same | read: `loops/handed.rs`, `handed_locals` | 2 files, about 100 lines | needs a design | neither |
| B6 | A token at a range whose count is the one asked only by arithmetic | LUS4001 after a cut, LUS4008 with none | read: `sliced.rs`, `cut_by`, and `request.rs`, `decided`: no equation of two addresses of two types | 4 or 5 files, past 400 lines by the reading | designed (`b6-design.md`); waits on B15 | neither |
| B9 | A turn that ticks a log of the program's own monoid, then `spend` | LUS2001, the same | read in part: `log_entries.rs`, `as_join` | 2 or 3 files, unknown | needs a design | a cache: one term, two values by when it was evaluated |
| B10 | Y with `h` a parameter of the scope | LUS3001, the same | read: `proof.rs`, `over_variable`, only for a binder the goal opens | 2 or 3 files, about 100 lines | needs a design | neither |
| B12 | `#[log]` before a forward declaration | LUS9004, then LUS1007 resting on it | not read | unknown | needs reading | neither |
| B13 | A call that is no term, read by a hole of its branch | LUS9002, the budget `stack` | not read | unknown | needs reading | a cache: a budget decides |
| B15 | `(e, .Reflexivity)` given where the equality of two such tuples is asked | LUS9003 at `writes.rs:512` | read: `fields_row` casts a field with no proof, which `construct` writes back through `written_back` | 3 files, 200 to 300 lines | designed: the row a telescope over the equalities before each field | neither |
| C1 | What reads the value of a definition that failed | LUS2001 said beside the failure | read: a failed definition is written as an `external` | 21 files, more than a day | needs a design | neither |
| C2 | LUS2057 at a type former declared ahead and defined with its header | warning, the same | not read | unknown | needs reading | neither |
| C4 | Two errors on one term of a function the checker runs | LUS2029 and LUS2030 | not read | small | needs reading | neither |
| D1 | `Gate(k)`, a type empty only by cases | LUS4023 | the text does not say | none until the text says | the text must decide first | neither |
| D2 | `Plain` of a `type` whose index leaves one constructor | LUS3005; one case LUS3001 | read: `whole` and `apart_in` of `bytes.lus`, the table of instances (`instances.rs`, `from_table`) | the index: `bytes.lus`, three lemmas, `model/`; the array: unknown | the owner decided the index; each half needs a design | neither |
| D4 | A shell that crosses a meeting, its `taken` naming a token that crosses before it | LUS4018 at the mend after it | the text opens the part (syntax.md, Where paths meet, Parts that differ) | none until the text says; then `crossing.rs` and `decision.rs`, the tuple of the meeting a telescope over what crosses | the text must decide first | neither |
| D3 | A candidate whose argument is a `match` that waits, every branch of another former | answers, LUS4020 | the text says such a candidate answers | none until the text says | the text must decide first | neither |
| D5 | A niche read at a value of a type that is neither a `Type` argument nor a key | `Found(items, key)` is 8 bytes in `main`, 16 in `binary_search` | read: the layout walk reads a fact off the type with its arguments put in; the text reads it as the declaration writes it, every argument that is no `Type` argument, key or field beside it unknown (compilation.md, Layout) | the layout walk (`luminus_rules_layout`): what a fact is read from | needs a design | the backend: one value with two layouts |
| E1 | `examples/lanes.lus` and `examples/tagged.lus` under the plain tuning | LUS9002, the budget `steps` | the shortcuts carry the count | unknown | needs a design | a cache: a budget passed depends on the work a shortcut saves |
| E2 | `region_operations.lus` and `an_address_moved_back...` cost the most | 4.3G and 64.6G as written | read in part: a neutral opened again at each comparison | unknown | needs a design | a cache, as E1 |
| E3 | A part asked of several pieces, compared by `q <= p` | `arc.lus` 42.5G | not read | unknown | needs reading | neither |
| E5 | The region grows outside a run of the machine, and no budget sees it | LUS9002 at `steps`, 738 MB held | read: `space` is asked only inside a run | 2 files | needs a design | a cache: what is held |
| F1 | U11: moves taken up that wait again inside their place | no program | read | unknown | needs a design | neither |
| F2 | X: about fifty writers announce the subject after the part | no program | read | unknown | the fix is known | neither |
| F3 | D: a call judged at its site that names a binder the goal opens | no program | read | unknown | needs a design | neither |
| F4 | A `match` on a `type` declared ahead with no constructor built yet | no program | read | unknown | needs a design | neither |
| F5 | The roles a `std` lacks, read as offered | no program | read | small each | the fix is known | neither |
| F6 | A part walked later read where it is placed | no program | read | unknown | needs a design | a cache: the order of the log |
| G1 | The marks of an attempt still written by hand | no program fails | read | unknown | needs a design | neither |
| G2 | The layers of the rules after the ports | no program fails | read | unknown | needs a design | neither |
| G3 | What an order of the work still reaches | no program fails | read | unknown | needs a design | a cache: an answer read "no" of an unknown |

## Accepted where the text refuses

### A1. A mend beside a token neither proved the same nor apart

Accepted. tokens.md, The address: "one neither proved the same, apart, nor
in one of those places is LUS4008". `by_address` (`address.rs`) keeps the
doubt and reports it only where nothing answers; here the pieces of
`record` answer. `data` is at an address of a parameter of another type,
and the checker states `apart` only of two accesses of one type (fact 2
of tokens.md, ranges apart, is not stated over two types).

It cannot accept a program wrong at run time. `record` and `data` are
both held whole, at part 1, so no cell is in both: two tokens of a cell
held at once have parts that sum to at most 1 (Iris, `mapsto_valid_2`).
The mend takes the pieces it cut from `record`, which is what is there.
So the text refuses a program for want of a proof, not a wrong one.

The text decides first: either fact 2 over two types, as a fact of
ranges the arithmetic reads, with the number of a field's address
(memory.md, A record in a cell); or a token held whole is apart from
every other token held, which states what the model already holds. With
the first, a record with padding still has cells no access holds, so its
mend stays LUS4008 there.

```
(Pointer, Access) = std.memory;
Pair = type { (first: u64, second: u64) };
external keep: function (pair: Pointer(Pair), places: ghost Pair = _, record: Access(pair, places) = _) -> (record: Access(pair, places));
step = function (n: Natural, pair: Pointer(Pair), places: ghost Pair, record: Access(pair, places),
    bytes: Pointer(Array(u8, n)), cells: ghost Array(u8, n), data: Access(bytes, cells))
    -> (record: Access(pair, _) = _, data) {
    first = pair.first;
    mutable pair.first = first;
    keep(pair = pair);                                    // accepted
    (data)
};
```

## Refused where the text accepts

### B1. The 20 meetings of `mend_named_by_a_field` under `through-loop`

`cargo test -p luminus_cli --test programs -- net=meetings pairs=all
memory/mend_named_by_a_field` says 20 failed, the 20 of
`scratchpad/structure/pairs/memory.txt`: LUS4018 in 14, and LUS2002 in 6
(`through-loop` with `under-waiting-match`, `under-default` or
`binding-with-else`, in either order). Each meeting is the program with
the value of a statement passed through a loop that leaves at once.

The program carries a record whose field `shell` names the field `key`
before it (`taken = [.(key)]`). The head made the part for `taken` a
function of the written variables and the opened binder alone, so the
mend, which cannot wait, could not keep it. The fix of `b1-design.md`,
The second cause, is built on the branch `f6/parts-over-carried-values`
(`8e980ec0c`): a part is a function of the binders before its value, the
values carried before it too, and six readers change, the sixth `holds`,
where a turn gives the binder of `key` back. There the 20 are 0, the
folders `matching`, `tokens` and `memory` pass, and a real loop that
carries such a record passes, mended at its exit.

It is not landed: `library/stream.lus` says LUS2001 at the turn of its
loop `writes`, "expected `Effects(done)`". A part typed over the values
carried before it is read with their types, so the relation of two
addresses (`relation.rs`), a step that cannot wait, meets the part at the
log of the `Effects` carried first, and keeps it (`heads.rs`, `keeps`);
the turn adds to the log, and the call does not fit. The text says a step
"reads `t0` under what the turns add, and keeps nothing for it"
(values.md, `loop`, The carried type). Holding `keeps` to that alone
refuses `examples/halves.lus` (LUS2002 at `loop cells`): a step there
must read the index with its part open, which no step does yet. That is
the design B1 waits on.

```
(Pointer, Access, Shell) = std.memory;
external Key: tracked Type;
#[instance]
external no_mask_of_key: NoMask(Key);
Locked = type { (count: u64, key: Key) };
mended = function (at: Pointer(Locked), v: ghost Locked,
    parts: (count: Access(at.count.pointer, v.count), key: Key, shell: Shell(at, v, taken = [.(key)])))
    -> (whole: Access(at, v)) {
    { meeting: (whole: Access(at, v)) = loop meeting_loop { meeting_loop.break((whole = _)) }; meeting } // LUS4018
};
```

### B2. M2: an entry that waits for its type and holds a call

LUS4008 at the end of `f`, at `(value = pair.a)`. With `S = Half, R =
Summed` written it passes, and so it does with `values = pair.a.pointer`.
A part kept with a place (`waiting.rs`, `reserve_place`) whose block runs
a call is a new value where it is taken up (`writes.rs`,
`settle_reserved`), where syntax.md, Unification, reads "a term over names
in scope": so `back.values` is not known to be `pass(pair.a.pointer)`, and
the token given back is in doubt. The answer then follows when `S` is
solved, which a cache that solves it earlier would change.

```
(Pointer, Access) = std.memory;
Half = (values: Pointer(u64), item: ghost u64 = _, read: Access(values, item) = _);
Summed = function (state: ghost Half) -> Type { (read: Access(state.values, state.item)) };
external give: function (S: Type = _, R: function (state: ghost S) -> Type = _, state: S, run: function (state: S) -> R(state))
    -> (made: Result(R(state), (back: S, same: back == state)));
external sum_half: function (state: Half) -> Summed(state);
pass = function (at: Pointer(u64)) -> Pointer(u64) { at };
f = function () -> (value: u64, one: value == 1 = _) {
    pair: (a: u64, b: u64) = (a = 1, b = 2);
    match give(state = (values = pass(at = pair.a.pointer)), run = sum_half).made {
        .Ok(value = got) { (read) = got; }
        .Error(reason = (back, same = same)) { (values) = back; }
    };
    (value = pair.a)                                        // LUS4008
};
```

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

LUS4001: "`consume(...).right` is used once, and a path ends without
using it". It was LUS4008 before. Read: `cut_by` (`sliced.rs`), where the
count asked is the cells left only by arithmetic (`SameNumber::ByArithmetic`),
cuts the token at the count asked; the piece after holds no cell, but it
is a token, used once, that nothing takes. The text answers the request
with the piece proved the same, cast along the equation of the two counts
(tokens.md, The address; proofs.md, Equal types), so no piece is left.
The count stands in the type of the range and of its content, so the cast
is along a family over the count, which no cast the search writes reads.
The design is `b6-design.md`: the token cast along `ap` of a family over
the count and the proof that it is the token's, in place of the cut,
about 200 lines. The second program needs no hypothesis beyond `i < n`.

Read further in F.4 (`scratchpad/plan.md`), which stopped before any
code. The cause is not the cut: a token at the range asked, with its count
the one asked only by arithmetic, is refused with no cut at all (the third
program, LUS4008, "the two are not of one type, and no equation of them
can be stated", `request.rs`, `decided`). So the fix is where a token
proved the same at an address of another type is cast, which `cut_by`
and the comparison of two addresses (`address.rs`, `compare`,
`Relation::Equal`) both reach. The text says how (proofs.md, Equal types):
where a later argument's type reads one that differs, the two types are
proved equal whole by decided equality, which casts the later argument
along the equation. Decided equality cannot today: the cast of the
address between two `Pointer` types waits (`cast_opened`), so its cast
congruence answers nothing. And the type asked needs the content at the
other count, a `cast` with its proof, which no writer of the checker
makes as a value. The family over the pair of `b6-design.md` is one
proof of the equation; written by hand with the prelude's `cast`, the
rules refused it twice: decided equality did not prove `(r, .Reflexivity)`
equal to `(m, e)`, which it now does (`tuple_head` reads a tuple's
positions as a constructor's), and the tuple of their equality written
out is a fault of the compiler (B15). The checker's cast would be checked
by the same rules, so B15 comes first. What grew: the family over the
pair written as a solved hole (a tuple type of a value, its fields read
in its body, a `cast` and a `congruence` inside), the two tuples and
their proof named in front, a cast in front from planned casts, and the
second place that reaches it: past 400 lines.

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

### B10. Y with `h` a parameter of the scope

LUS3001 at the `_`, "the hypotheses read are none". proofs.md, Cases:
"each hypothesis that reads `e`" is taken over. Read: `over_variable`
(`luminus_rules_writer`, `proof.rs`) writes the hypothesis at the weak
heads `waited` (`luminus_checker_search`, `cases.rs`) read only for a
binder the goal opens, which is the shape of `arc.lus` and passes
(`propositions/cases_on_a_value_a_call_unfolds_to.lus`). Read so for a
fact of the scope, `Filled(q)` is split at what its definition unfolds
to, and `memory/filled_by_field.lus` runs the budget of splits out. It
wants the rule `Within::made` keeps for variables ("not of what a
recursion unfolds to") applied to a value taken over; a first try did not
end the splits.

```
(Phase) = std.atomic;
phase_of = function (value: u64 = _, zero: Decision(value == 0)) -> Phase {
    match zero {
        .Yes { .Final }
        .No { .Open }
    }
};
count_rule = function (value: u64) -> Phase {
    phase_of(value == 0)
};
f = function (x: u64, h: count_rule(x) == .Held) -> Empty { _ };   // LUS3001
```

### B12. `#[log]` before a forward declaration

LUS9004, "the compiler does not build `log` before a forward declaration
yet", and LUS1007 at the definition, "`Kept` is defined before". syntax.md,
Definitions, Attributes: "An attribute before a forward declaration is one
of the definition it declares". The second error rests on the first,
which errors.md, What a run reports, does not report. Not read.

```
#[log(items = list_monoid())]
Kept: function (T: Type, items: List(T)) -> Type;          // LUS9004
Kept = type (T: Type, items: List(T)) { Kept };             // LUS1007
```

### B13. A call that is no term, read by a hole of its branch

LUS9002, the budget `stack`, at the `match` of `by_call`; `bound`, the
same with the call bound first, passes. syntax.md, `match`, Refinement:
"a hole reads it as the call, with the hypothesis of the branch". It was
LUS3001 before. Not read.

```
external Token: tracked Type;
Bounded = function (o: Option(u64)) -> proposition Type {
    match o {
        .None { Unit }
        .Some(value) { natural(value) < 10 }
    }
};
external lookup: function (token: Token) -> (token: Token, found: Option(u64), small: Bounded(found));
by_call = function (token: Token) -> (token: Token, r: u64) {
    match lookup(token).found {                                // LUS9002
        .None { (token = _, r = 0) }
        .Some(value = v) { (token = _, r = v + 1) }
    }
};
```

### B16. A block written as a statement, a range cut inside it

LUS4018 at the second `consume`: no access is in scope for the rest
after the first cell. The end of a block is a meeting of one path
(syntax.md, Where paths meet), and the token the cut left leaves it. With
the block bound, `u: Unit = { ... };`, it passes, and so it does with the
block written as a loop that leaves at once. Not read.

```
(Pointer, Access, at_offset) = std.memory;
external consume: function (k: Natural = _, at: ghost Pointer(Array(u64, k)), c: ghost Array(u64, k) = _, held: Access(at, c) = _) -> Unit;
after_one = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, inside: i < n,
    c: ghost Array(u64, truncated_difference(n, i)),
    tail: Access(at_offset(at, i, count = truncated_difference(n, i)), c)) -> Unit {
    {
        consume(at = at_offset(at, i, count = 1));
        .()
    };
    consume(at = at_offset(at, .Successor(i), count = truncated_difference(truncated_difference(n, i), 1)));   // LUS4018
    .()
};
```

### B17. A loop given as the value of another loop's `break`

The range of a token carried through two loops, which `through-loop`
showed in 18 meetings of B1's program (the inner loop asked the token
whole, `Access(at_offset(at, i), .Initialized(c))`, where only the rest
after its first cell was held), comes down to no range and no cut. A
token around two loops, the inner one written as the value of the outer
one's `break`, is lost after them: LUS4018 at `(whole = _)`. With
`(whole = whole)` it says why: "`loop inner { inner.break(.()) }._` is
used once, and a path ends without using it". The inner loop's result is
the tuple of its value and the tokens that leave it, the token in its
field `_`, and nothing opens that field. Bound first, `v: Unit = loop
inner { ... }; outer.break(v)`, it passes, and so does a block or a call
in the place of the inner loop. Where both loops are named
`meeting_loop`, as the rewrite writes them, it is LUS9003, "this reads
what is not known yet".

The text accepts it. values.md, `loop`, The carried type: "The entry of
a loop, each call of its name and each exit are one meeting", and
syntax.md, Where paths meet: "A token in scope at a meeting leaves as a
token of the scope outside, whether a local named it or not, or in the
value." The token leaves the inner loop at its exit and the outer one at
its `break`. What values.md says of a step inside the loop, "A part such
a step reads is kept, its value at the entry, and a call that gives it
another value is LUS2001 at the call. Where a turn changes it, the loop's
list states the token as an invariant", is not what fails here: neither
loop turns.

Probed, not read to the line: a part whose tuple holds what leaves it is
opened in front of its statement (`writes.rs`), and a `break` hands its
value to the outer loop's meeting (`jumps.rs`, `jumped`;
`meetings::meeting::broken`), which asks what is live before anything
opens the inner tuple. 2 files, 50 to 150 lines by that reading.

```
(Pointer, Access) = std.memory;
kept = function (at: Pointer(u64), v: ghost u64, whole: Access(at, v)) -> (whole: Access(at, v)) {
    u: Unit = loop outer { outer.break(loop inner { inner.break(.()) }) };
    (whole = _)   // LUS4018
};
```

### B18. A token bound from a call's result gives no fact of one token

A token bound from the result of a call, `(at = at, v = v, h = h) =
make(p)` with `h: Access(at, v, part = p)`, gives the hole after it no
fact of one token: `wants(p, _)`, whose hole asks `p <= 1`, is LUS3001,
"the hypotheses read are none". The same token as a parameter of the
function gives `p <= 1`, and the program passes.

The text accepts it. tokens.md, What the checker knows of the tokens it
holds: "A fact of one token is stated of any token held in the program",
and Decided arithmetic states the first fact, the part at most 1, where
it reads the part of an access. `h` is held after the call as it is held
as a parameter.

Not read. Where to start: `token_facts.rs`, which tokens are entered in
the index the facts are stated from, and whether a token bound by a
tuple pattern from a call's result is entered.

```
(Pointer, Access, Part) = std.memory;
external give: tracked function (at: Pointer(u64), v: ghost u64, p: Part, h: Access(at, v, part = p));
external make: tracked function (p: Part) -> (at: Pointer(u64), v: ghost u64, h: Access(at, v, part = p));
external wants: function (p: Part, whole: p <= 1) -> Natural;
param = function (at: Pointer(u64), v: ghost u64, p: Part, h: Access(at, v, part = p)) -> Natural {
    n = wants(p, _);   // accepted
    give(at, v, p, h);
    n
};
result = function (p: Part) -> Natural {
    (at = at, v = v, h = h) = make(p);
    n = wants(p, _);   // LUS3001
    give(at, v, p, h);
    n
};
```

## Messages and warnings

### B15. The equality of two such tuples written out

LUS9003, "what the compiler reads at
`luminus_rules_typing/src/kernel/readback/writes.rs:512` is malformed",
at `.Reflexivity` in `equal = (e, .Reflexivity)`. The text accepts it:
the equality at a tuple type is the tuple of the equalities of the
fields, "the field of `a` is cast along `ap` of its type over the
earlier fields" (theory.md, Equality), here a proof of `r == m`, and
"Two proofs of one proposition convert" (theory.md, Conversion).

Read, with the trace of the fault: `construct`
(`luminus_checker`, `constructors.rs`) checks `.Reflexivity` against
the row's second field, `Equal(T = r == m, cast(...), e)`, and takes its
parameters from that type through `written_back`. The cast there is the
one `fields_row` (`luminus_rules_conversion`, `equality.rs`) made with no
proof (`cast_value`), since the row's types are one run of values found
when the row is opened (`RowNode::Fields`), over no binder. The quote
refuses a cast with no proof, "no term says it" (`quote.rs`), and
`stated_value` makes that the fault. `give_cast`, the rows of two types
of one shape, makes the same cast. Given in the field as `_`, or at the
top as `e == f`, it passes: nothing is written back.

The fix at the cause: the row of the fields is a telescope over the
equalities of the fields before each, as the row `Over` is over its
binders, and each field's cast is along `ap` of its type over those
fields, at the equalities given, so a term says it. 3 files of
`luminus_rules_conversion` and `luminus_values` (`equality.rs`,
`telescope.rs`, `nodes.rs`), 200 to 300 lines by the reading: past the
bound of this task, not begun.

```
(Pointer, at_offset) = std.memory;
external Holding: function (T: Type = _, at: Pointer(T), c: ghost T) -> ghost Type;
recounted = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, r: Natural, m: Natural, e: r == m,
    c: ghost Array(u64, r), tail: Holding(at_offset(at, i, count = r), c)) -> Unit {
    moved = cast(
        T = (k: Natural, h: r == k),
        from = (k = r, h = .Reflexivity),
        to = (k = m, h = e),
        Family = function (p: (k: Natural, h: r == k)) -> Type { Holding(at_offset(at, i, count = p.k), cast(Family = function (j: Natural) -> Type { Array(u64, j) }, value = c, equal = p.h)) },
        value = tail,
        equal = (e, .Reflexivity));   // LUS9003
    .()
};
```

### C1. What reads the value of a definition that failed

LUS2001 "expected `Equal(bad(w), 1)`, found `Equal(bad(w), bad(w))`"
beside the error of `bad`. errors.md, What a run reports: "What needs
more of a part that failed than the type it declares, its value [...],
rests on it and is not checked." Read: a failed definition is written as
an `external` (`luminus_terms/src/builder.rs`, `assume`), which nothing
tells from a declaration, so a comparison that reads its call answers
apart. What it needs: a declaration of its own for a definition that
failed, holding the evidence that an error was said, which conversion
reads as a part that waits and is never said; beside it the 31 matches on
`Declaration` (21 files). Conversion waits only on an open entry of the
check (`Refusal::Stuck`), and a member failed in another block has none,
so each check would make one entry for each failed member it reads, never
solved; the evidence would be made by the rules' `ErrorsSaid`. More than
a day; the owner decided it is not built now.

```
bad = function (w: u64) -> Natural { .Nil };
uses = function (w: u64) -> Unit {
    same: Equal(bad(w = w), 1) = .Reflexivity;              // LUS2001
    .()
};
```

### C2. LUS2057 at a type former declared ahead and defined with its header

"a `ghost function` does not take a value used once" at the binder of
the definition; defined alone, it says nothing. theory.md, Three kinds of
function, warns only in a function written `ghost function`. Not read.

```
(Name) = std.logical;
(Stake) = std.invariant;
State = (name: Name = _, stake: Stake(name, 1/2) = _);
Back: function (state: State) -> Type;
Back = function (state: State) -> Type { (stake: Stake(state.name, 1/2)) };   // LUS2057
```

### C4. Two errors on one term of a function the checker runs

LUS2029 "a `constant` is stuck" and LUS2030 "a variable of the program
[...] give a key or a constant a closed term", both at `x`. values.md,
Functions the checker runs, says LUS2030; the first rests on it. Not read.

```
square = function (n: u64) -> constant u64 { n };
given_variable = function (x: u64) -> u64 { square(n = x) };   // LUS2029, LUS2030
```

## Where the text must decide

### D1. A type empty only by cases

LUS4023 at the meeting, where the path that called `stop` holds `g:
Gate(k)`, and `Gate(k)` is `Exited` for every `k`. The search and the
count agree. theory.md, Rules, rule 5: "A path that holds a value of a
type with no constructor that can be built [...] has ended", and "a
field's type that waits on [the fields before it] is read over every value
of them". That reading over every value is written for the fields before
a field; the text does not say whether the type of a local is read so over
a binder of its function, here `k`. Read so, the program is accepted; read
as written, a stuck `match` has no constructor to read, and LUS4023 is
right (`luminus_rules_conversion/src/types/built.rs` answers rule 5).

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

### D2. `Plain` of a `type` whose index leaves one constructor

proofs.md, `Plain`: "a `type` of which exactly one constructor can be
built [...], of plain fields" is plain, and "a type with no tag whose
indices tell its constructors apart" is not. `Sized(0)` is both: its index
leaves `Small` alone. The compiler says LUS3005. The owner decided that
`Plain(Sized(0))` holds. Beside it, `Plain(Array(Tok, 3))`, cells of no
byte, is LUS3001 at the hole, where the text gives LUS3005.

```
(Plain) = std.bytes;
Tok = linear type { Tok };
no_byte_cells = function () -> Plain(Array(Tok, 3)) { _ };           // LUS3001
Sized = type (n: Natural) { Small(x: u8): Self(0), Large(y: u16): Self(1) };
indexed = function () -> Plain(Sized(0)) { _ };                      // LUS3005
```

**The index.** `Sized` needs no tag, so it is laid out with no tag, at the
size of its largest record, at every index (compilation.md, Layout). It
cannot be laid out at `Sized(0)` as `Small` alone: `Sized(n)` and
`Sized(0)` convert where `n` is `0`, and their layouts must be equal.
`Valid` asks `whole(layout(T))`, which is `.No` at `.Untagged`
(proofs.md, `Valid`; `bytes.lus`, `whole`). So `Plain(Sized(0))` holding
needs `whole` to read an untagged layout through its records, as it reads
a tagged one: the type fixes the record, since at each index at most one
constructor fits. That is sound. But `layout_apart` (`bytes.lus`), an
`external` that `model/` proves, gives `apart_in` from `whole`, and
`apart_in` is `.No` at `.Untagged` too. Three lemmas rest on that
(`value_reads_from_its_window`, `value_is_exact_window`,
`value_reads_alike_from_same_bytes`, each `match laid { }`). The change
reaches the sentence of `whole`, `whole` and `apart_in`, the three
lemmas, the proof of `layout_apart` in `model/`, and the walk of `Plain`
(`judgment.rs`, `former`), which would read the one constructor that
fits the arguments.

**The array.** The hole is filled by the table of instances
(`instances.rs`, `from_table`) before the walk of `Plain` reads it:
`array_of_plain_is_plain` with `each` and `sized: 0 < size(T)` left out.
`each` is decided as `Plain(Tok)`, which holds. `sized` is decided by
arithmetic, which fails with its own code, LUS3001. The walk reads the
same instance (`judgment.rs`, `declared`, `premises_hold`) and fails the
judgment at the first premise that fails, LUS3005, as proofs.md,
Objective, says of a premise of an instance. Two readers of one instance
give two codes. The fix is one reader, the walk, for a goal that is a
judgment. Its size is unknown.

### D3. A candidate whose argument is a `match` that waits

`library/arc.lus`, `drop`: `one_less` asks `seen: At(Seen(block.count.pointer,
id, mine), here)` with `id` open, and two tokens answer, `At(Seen(...))`
and `At(TurnOf(...))`, whose `TurnOf` is a `match` on `count_rule(after)`
that waits. tokens.md, The search: "one that unification cannot tell yet,
as a call that waits, answers as well", so the library names the `Seen` it
means (`seen = seen_written`). The text could decide instead that a
candidate whose argument is a `match` that waits, every branch of which
has another former, does not answer. Nothing fails as written.

### D4. A shell that crosses a meeting, its `taken` naming a token that crosses before it

LUS4018 at `(whole = _)`. Both branches cut the access, and the three
pieces cross the meeting. The shell's `taken` is `[.(key)]` on each
path, the `key` of that path, a local of the `match`, so the meeting
opens it (`crossing.rs`, `names_inside`), an erased value each path
gives, and the mend after finds no token named in it. The text opens it:
"The parts of a token's type that differ between the paths are opened"
(syntax.md, Where paths meet), and on each path the part names that
path's token. The text could decide that a part naming a token that
crosses before it, on every path, is that token as it leaves, the tuple
of the meeting a telescope as the join point of a loop is (values.md,
`loop`, The carried type). Then `crossing.rs` would write the part as
the field before it, and `decision.rs` give it at each end. A loop's
exits meet so too: a shell carried through a loop and mended after it
is refused the same way, and mended at the exit inside the loop it
passes (B1, on its branch).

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

### D5. A niche read at a value of a type that is neither a `Type` argument nor a key

The compiler gives one type two layouts by where it is laid out. In
`examples/binary_search.lus`, `Found(items, key)` is `Option((index: u64,
holds: Holds(items, key, index)))`. In `main`, where `items` is the
closed list of nine, the layout walk reads `holds` as `index < 9`, which
leaves a niche: 8 bytes, `.None` a value of `index` (`luminus dump
copies`, layout `#7`). In the one copy of `binary_search`, where `items`
is a variable, the fact bounds nothing: a tag of 1 byte, the record at
8, 16 bytes (layout `#9`). The copy gives back the 16 bytes, and `main`
reads its result as the 8.

The text refuses the 8: a fact is read "as the declaration of its type
writes it, at the `Type` arguments and the keys of that type and at the
fields beside `f`, every other argument unknown", since "A type has one
layout in every copy that holds it and under every equation a proof
gives" (compilation.md, Layout). `Holds` is declared with `items` no key,
so `index < length(items)` leaves no niche in `main` either, and `Found`
is a tag and an index, 16 bytes, at both.

The layout walk reads the facts off the tuple `Found` unfolds to, its
arguments already put in, where a closed `items` is a value like any
other. The fix is what the walk reads a fact from: at a declared type,
its declaration, with its `Type` binders and its keys put in, the fields
beside `f` where an argument is built of them alone, and every other
binder unknown; a comparison written in a tuple type itself bounds
nothing. Then no order of evaluation shows: the walk never asks whether
`Found` was opened.

## Costs and budgets

Instructions are counted with `/usr/bin/time -l`; the base of the
library, a file of one line, is 27.3G.

### E1. Two examples pass the budget `steps` under the plain tuning

`net=programs tunings=all examples/lanes examples/tagged`: both say
LUS9002, the budget `steps`, with no shortcut, no collection and the
smallest stacks, the events of each form read against the text
(`lanes.lus` 277, `tagged.lus` 55), and pass under every other tuning.
So the closing run fails on them. The shortcuts carry the count: the plain
path repeats work a shortcut holds once (E2). For a cache this is the
question to settle first: the budget counts steps, so a step a cache
saves is a step not counted, and a program can check within the budget
with the cache warm and pass the budget with it cold. errors.md, Limits:
"No answer depends on a budget"; a budget whose count follows what a
cache saved makes LUS9002 depend on the cache.

### E2. The costliest programs

As written, less the base: `concurrency/region_operations.lus` 4.3G,
`memory/an_address_moved_back_to_its_own_number.lus` 64.6G (54G before),
`loops/call_taken_up_late.lus` 7.9G,
`memory/mend_at_what_the_statement_asks.lus` 4.8G. Every tuning, each in a
check of its own (`tunings=all`), costs 647G, 1,479G, 423G and 388G
whole. The check with no shortcut takes 21.0 s, 45.2 s, 7.8 s and 5.1 s,
so the last two are costly no more. `region_operations`, 110 lines, costs
most with `stuck` off: a neutral found to open no further is opened again
at each comparison that meets it. `an_address_moved_back`, 33 lines,
costs 64.6G as written, where decided equality fits the moves of its law
to their binders for five holes. Not read further. At `6ac89907b` the
whole run picked for it no shortcut, no collection, the smallest stacks,
the events read against the text and the wakes held to the end of the
statement: it passed the 200 s of a piece there, 1,842 G instructions
alone, and the whole run failed.

### E3. A part asked of several pieces, compared by `q <= p`

Where several pieces are held and a request fixes its part, each piece is
compared by the two decided goals of `part_compared` (`moves.rs`), equal
and then below, so that two that each answer are LUS4020. Where a piece
is short, the goal below fails, and a failed goal of decided arithmetic
over fractions costs over half a billion instructions. `library/arc.lus`
costs 42.5G with the base, where the single equality cost 33.0G. Not read
further.

### E5. The region grows outside a run of the machine

The budget `space` is asked only inside a run of the machine, after a
collection (`luminus_values`, `machine.rs`, `collect_at`), and of the size
of a number. The region grows outside a run too, by every value
conversion, the readers and the deciders make, and no budget sees it.
The program below is LUS9002 at `steps` after 978G instructions, holding
738 MB: the field `rest` asks `Again(n)` again under one more hypothesis,
so the loop check of the deciders (`in_work.rs`, `asked_further_out`)
never meets it. Outside a run nothing knows the roots, so the region
cannot be collected there, and a bound on the bytes held would refuse at a
point that depends on when the last collection ran. What would hold is a
count no tuning moves: the bytes the region made since the definition
began, at each node made (`Region`, `luminus_values/src/value.rs`).

```
Again = ghost type (n: Natural) { (small: n < 3, rest: function (more: n < 4) -> Self(n)) };
again = function (n: Natural, small: n < 2) -> Again(n) { _ };       // LUS9002
```

## With no program

Each was tried once and no program reaches it.

- F1. Moves taken up that wait again inside their place for another
  cause than a default leave the entry that stood for their value
  unsolved: the owed comparison of the entry with the raised value waits
  on the entry alone (`unify.rs`, `owed_compared`). The defaults alone
  are handled (`tokens/a_request_waits_for_each_default_it_reads.lus`).
- F2. The writers of a field and of a call (`checked.rs`,
  `field_written`; `called.rs`, `call_written`, about fifty callers)
  announce the subject after the part they are given was written; where
  that part is a use of a local held `ghost`, the count reads it as a
  value. `moved_through` was fixed so (`tokens/moves_in_a_tracked_function.lus`).
  Tried: a call of a field of a record in a tracked function; it does not
  reach the shape. The fix is the one `moved_through` took, at each.
- F3. A call judged at its site that names a binder the goal opens, as a
  look whose content is the parameter of a function inside a value, is
  written in the goal and judged there (`luminus_rules_writer`,
  `writes.rs`, `closed_decided`). Lean lifts such a proof whole, closed
  over the inner binder too. The checker writes no such call: those it
  writes inside a function name only locals of the site.
- F4. A `match` with no branch for a constructor whose answer of rule 5
  waits on a member of the block declared ahead (`Shape::Ahead`,
  `built.rs`): coverage (`matching.rs`, `enter_constructor`) reads the
  wait as "can be built" and refuses with LUS2014, where the answer once
  the block is whole may be "never built". Tried: a `type` declared
  ahead, a `match` with no branch on it, then its definition of one
  constructor of an `Empty` field; it is accepted.
- F5. A `std` that lacks a role gets another answer than LUS1004 where
  these reads take the role as offered (`luminus_checker_state/src/roles.rs`):
  the deciders of `Valid` and of the contents (`LayoutOf`, `SizeOf`,
  `ToBytes`, `Full` answer LUS3005 or leave the hole); a contradiction
  (`contradicts`, `refuted_in_front`, the motive of a default branch read
  `Empty` as offered); the roles of `main`'s entry (`root_module.rs`); the
  fuel (`termination.rs`, `walks_again`; `fuel.rs`, `available`); and
  `merged` (`addresses.rs`, `natural_sum`). Tried: the library with
  `#[role(Empty)]` taken out; its own prelude then fails on `Equal`, so no
  program reaches the reads. A test needs a `std` with only the role taken
  out, as `a_form_needs_a_role_no_declaration_plays` (`command.rs`) does.
- F6. The search's index of a path reads no part walked later where it
  is placed (`path_index.rs`); the replay does. No part walked later ends
  a path now: a refutation an end gives is written where it stands
  (`meetings.rs`, `met`).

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

A reader of the rules that may say "no" of an unknown carries a mark of
`as_it_stands` with its reason: 50 marks of items (34 of the rules, 16 of
the checker) and 146 of modules (`tidy/src/counts.rs`). The 33 a program
reaches were read against the text (`scratchpad/structure/designs/unrefused.md`,
4). Nothing refuses the next one written but the reason its mark must
give. A walk that reads in another order than the text is refused for two
orders, the scrutinee's statement before the rows and the result of a
call before its entries (`luminus_checker_state`, `events.rs`, under the
plain tuning). The other forms whose events the text orders have no row:
a label or a loop, a binding, a role's body, a refutation. For a cache
this is where an answer could follow the order of the work.
