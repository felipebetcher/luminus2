# Failing programs

What the compiler says otherwise than `language/` at `6828d7efd`. Every
program below was run there, with
`compiler/target/debug/luminus check --root std=library PATH`, and the
meetings with the net, `pairs=all`. Git keeps what was closed.

The quick run passes: `programs: 889 programs, 0 failed, 0 owed`. `OWED`
is empty, and so is `tests/meetings/waits.txt`. What fails is in two
places: the closing run (the meetings of B1, and E1 under the plain
tuning), and the small programs below, which no test holds.

"Read" means the function named was read and the claim follows from it.
"Probed" means small programs were run to narrow it. "Not read" means
only the error is known. A size counts the files and the lines a fix
would touch, a guess from the reading, not a fix tried.

Nothing below is a program the compiler accepts that would be wrong at
run time. The one acceptance the text refuses (A1) is of a program that
is right at run time and that the text has no proof for.

| # | What | Today | Cause | Size | Difficulty | Matters for |
|---|---|---|---|---|---|---|
| A1 | A mend beside a token neither proved the same nor apart | accepted; the text says LUS4008 | read: `address.rs`, `by_address` reports a doubt only where nothing answers | 2 files, 100 to 200 lines | the text must decide first | neither: right at run time |
| A2 | A loop that carries an access to an array and writes a cell, another token beside | LUS9003 at `meetings/decision.rs:367` | read: `give` runs before the meeting is decided | 1 or 2 files, 20 to 60 lines | the fix is known | a fault; no program of the library has it |
| B1 | The 38 meetings under `through-loop` | the same 38: LUS4008 in 32, LUS2002 in 6 | probed: a carried token whose address has steps is read at the loop's head as a part with none | 2 or 3 files, 50 to 150 lines | needs a design | neither; the closing run |
| B2 | M2: an entry that waits for its type and holds a call | LUS4008; now with a program | read before: `reserve_place`, `settle_reserved` | 3 to 5 files, 200 lines or more | needs a design | a cache: the answer follows when an unknown is solved |
| B3 | R: a record opened into names before a loop that reads it whole | LUS4018, the same | read: `loops/handed.rs`, `handed_locals` | 2 files, about 100 lines | needs a design | neither |
| B4 | A token at the name a slice gave, at the end of its cell | LUS2001, the same | probed: the content asked empty is not forgotten; kin to K2 | 1 or 2 files, 30 to 80 lines | needs reading | neither |
| B5 | A range from an offset that is no 0, filled, then asked whole | LUS2001, the same | probed: the cut writes `truncated_difference(from, 0)` | 1 file, 10 to 30 lines | needs reading | neither |
| B6 | A range that ends where the token ends only by arithmetic | LUS4001, another error (was LUS4008) | read: `sliced.rs`, `cut_by` leaves a piece of no cell | 2 or 3 files, 100 to 200 lines | needs a design | neither |
| B7 | A request answered by a token of another declared former | LUS4020; now with a program | read: `token_requests.rs`, `data_member` | 1 file, 5 to 10 lines | the fix is known | neither |
| B8 | `decide(_)` whose `_` the type expected fixes | LUS2002, the same | read: `walk/entries.rs`, `sort_waits` | 1 or 2 files, 20 to 40 lines | the fix is known | neither |
| B9 | A turn that ticks a log of the program's own monoid, then `spend` | LUS2001, the same | read in part: `log_entries.rs`, `as_join` | 2 or 3 files, unknown | needs a design | a cache: one term, two values by when it was evaluated |
| B10 | Y with `h` a parameter of the scope | LUS3001, the same | read: `proof.rs`, `over_variable`, only for a binder the goal opens | 2 or 3 files, about 100 lines | needs a design | neither |
| B11 | `luminus check` checks no file as a build | LUS4018 on `examples/arc_shared.lus` 61 and `examples/flag.lus` 155, which the net accepts | read: the command never calls `Sources::build` | 1 or 2 files, 20 to 40 lines | the fix is known | a backend: its command builds |
| B12 | `#[log]` before a forward declaration | LUS9004, then LUS1007 resting on it | not read | unknown | needs reading | neither |
| B13 | A call that is no term, read by a hole of its branch | LUS9002, the budget `stack` | not read | unknown | needs reading | a cache: a budget decides |
| C1 | What reads the value of a definition that failed | LUS2001 said beside the failure | read: a failed definition is written as an `external` | 21 files, more than a day | needs a design | neither |
| C2 | LUS2057 at a type former declared ahead and defined with its header | warning, the same | not read | unknown | needs reading | neither |
| C3 | LUS2057 at a value cast along a contradiction | warning, the same | read: the warning reads the family the checker writes | 1 file, 10 to 20 lines | the fix is known | neither |
| C4 | Two errors on one term of a function the checker runs | LUS2029 and LUS2030 | not read | small | needs reading | neither |
| D1 | `Gate(k)`, a type empty only by cases | LUS4023 | the text does not say | none until the text says | the text must decide first | neither |
| D2 | `Plain` of a `type` whose index leaves one constructor | LUS3005; one case LUS3001 | the text says it both ways | 1 file, small | the text must decide first | neither |
| D3 | A candidate whose argument is a `match` that waits, every branch of another former | answers, LUS4020 | the text says such a candidate answers | none until the text says | the text must decide first | neither |
| E1 | `examples/lanes.lus` and `examples/tagged.lus` under the plain tuning | LUS9002, the budget `steps` | the shortcuts carry the count | unknown | needs a design | a cache: a budget passed depends on the work a shortcut saves |
| E2 | `region_operations.lus` and `an_address_moved_back...` cost the most | 4.3G and 64.6G as written | read in part: a neutral opened again at each comparison | unknown | needs a design | a cache, as E1 |
| E3 | A part asked of several pieces, compared by `q <= p` | `arc.lus` 42.5G | not read | unknown | needs reading | neither |
| E4 | One copy per instance of a type argument that mentions a variable | as before | read: `copies.rs`, `walked_before` keys by the values as they stand | 2 or 3 files | needs a design | a cache: the key of a copy |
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

## Accepted where the text refuses, and faults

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

### A2. A loop that writes a cell, with another token beside

LUS9003 at the exit, "what the compiler reads at
`luminus_checker/src/meetings/decision.rs:367` is malformed". Read: `give`
reads `meeting.decided`, which is not set. The end of the meeting of the
exits is given (`Step::Meet`) once the type it waits on is solved, and
here that type is solved before the meeting is decided. Without `record`,
or without the write, it says what the text says. The fix is known: the
step is taken up once its meeting is decided, not only once its type is
solved (`walk/steps.rs`, `meetings/`).

```
(Pointer, Access) = std.memory;
Pair = type { (first: u64, second: u64) };
m = function (n: Natural, pair: Pointer(Pair), places: ghost Pair, record: Access(pair, places),
    bytes: Pointer(Array(u8, n)), cells: ghost Array(u8, n), data: Access(bytes, cells))
    -> (record: Access(pair, _) = _, data: Access(bytes, _) = _) {
    loop turn (now: ghost Array(u8, n), data: Access(bytes, now)) {
        .Yes = 0 < n else { .No { } };            // LUS9003
        mutable bytes[0] = 0;
        turn()
    };
    (record = _, data = _)
};
```

## Refused where the text accepts

### B1. The 38 meetings under `through-loop`

`cargo test -p luminus_cli --test programs -- net=meetings pairs=all
memory/mend_named_by_a_field memory/range_after_the_first_cell_of_a_token`
says `234 checks, 38 failed`, the 38 of
`scratchpad/structure/pairs/memory.txt` line for line: LUS4008 in 18 of
`range_after_the_first_cell_of_a_token` and 14 of `mend_named_by_a_field`,
and LUS2002 in 6 of `mend_named_by_a_field` (`through-loop` with
`under-waiting-match`, `under-default` or `binding-with-else`, in either
order). Each meeting is the program with the value of a statement passed
through a loop that leaves at once.

One cause for the 32 of LUS4008, probed. A loop carries a token typed at
its head as its former over parts, one unknown for each argument
(`heads.rs`): inside the body the address is a part, a variable with no
steps. The search compares addresses by their steps (`relation.rs`,
through `addresses::read`); a part has none, so the relation is `Other`,
and the two are compared whole by `same_argument`, which finds them of two
types ("the two are not of one type, and no equation of them can be
stated", `request.rs`). What the probes show: a carried token at a root,
`at`, cut to a range in the loop passes; a carried token at a range,
`at_offset(at, i, ..)`, asked at another range of it, even its first cell,
fails; a token at a field asked at that field passes, and a record mended
from a field piece fails. So it is a token whose address has steps, asked
at another address. The 6 of LUS2002 are the same meetings under a
`match` or a default; not read, likely the same request left to the end of
its statement. The fix reads the steps of a carried address where the
search stands, keeping the part as a step that cannot wait keeps it
(`heads.rs`, A step that cannot wait): a design, in `addresses.rs` and
`relation.rs`.

```
(Pointer, Access, at_offset) = std.memory;
external consume: function (k: Natural = _, at: ghost Pointer(Array(u64, k)), c: ghost Array(u64, k) = _, held: Access(at, c) = _) -> Unit;
after_one = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, inside: i < n,
    c: ghost Array(u64, truncated_difference(n, i)),
    tail: Access(at_offset(at, i, count = truncated_difference(n, i)), c)) -> Unit {
    loop meeting_loop {
        consume(at = at_offset(at, i, count = 1));         // LUS4008
        meeting_loop.break(.())
    };
    consume(at = at_offset(at, .Successor(i), count = truncated_difference(truncated_difference(n, i), 1)));
    .()
};
```

```
(Pointer, Access, Shell) = std.memory;
external Key: tracked Type;
#[instance]
external no_mask_of_key: NoMask(Key);
Locked = type { (count: u64, key: Key) };
mended = function (at: Pointer(Locked), v: ghost Locked,
    parts: (count: Access(at.count.pointer, v.count), key: Key, shell: Shell(at, v, taken = [.(key)])))
    -> (whole: Access(at, v)) {
    { meeting: (whole: Access(at, v)) = loop meeting_loop { meeting_loop.break((whole = _)) }; meeting } // LUS4008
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

### B4. A token at the name a slice gave, at the end of its cell

LUS2001 where `f` ends, expected `Access(at_offset(data, 0),
.Initialized(take(4, replicate(8, .Uninitialized))))`, found `Access(left,
.Initialized(contents([1, 2, 3, 4])))`. The end of the local's cell asks
each piece with its cells emptied, and the piece came back through
`Summed(state)`. Probed: with the address written `at_offset(data.pointer,
0, count = 4)` in place of `left`, the addresses agree and the contents
still differ; with a write to `data` before the end, it passes. So the
content asked empty, spelled `take(4, replicate(8, .Uninitialized))`, is
not forgotten before the comparison, which memory.md, Forgetting, does;
`cells_asked_empty` (`moves.rs`) is the reader K2 added for this, and
whether it is asked here is not read.

```
(Pointer, Access, slice) = std.memory;
Half = (values: Pointer(Array(u64, 4)), items: List(u64) = _, long: length(items) == 4 = _, read: Access(values, items) = _);
Summed = function (state: ghost Half) -> Type { (read: Access(state.values, state.items)) };
external sum_half: function (state: Half) -> Summed(state);
f = function () -> u64 {                                    // LUS2001
    data: Array(u64, 8) = [1, 2, 3, 4, 5, 6, 7, 8];
    (piece = left) = slice(at = data.pointer, from = 0, count = 4);
    got = sum_half(state = (values = left));
    (read) = got;
    0
};
```

### B5. A range from an offset that is no 0, filled, then asked whole

LUS2001 at the mend, where memory.md, At an index, mends it. The pieces
are cut at `truncated_difference(from, 0)` (`relation.rs`, `difference`
of the first cell), and the content mended reads `take(
truncated_difference(natural(from), 0), cells)`, which decided equality
does not take to `take(natural(from), cells)`. Probed by the message; not
read further.

```
(Pointer, Access, slice) = std.memory;
external filled: function (n: Natural = _, at: Pointer(Array(u64, n)), before: ghost Array(u64, n) = _,
    held: Access(at, before) = _) -> (after: ghost Array(u64, n), held: Access(at, after));
later = function (n: Natural = _, at: Pointer(Array(u64, n)), cells: ghost Array(u64, n) = _,
    held: Access(at, cells) = _, from: u64, count: u64, within: from + count <= n = _)
    -> (after: ghost Array(u64, n) = _, held: Access(at, after) = _) {
    (piece) = slice(at = at, from, count);
    filled(at = piece);
    (after = _, held = _)                                   // LUS2001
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
is along a family over the count, which no cast the search writes reads:
a design. The second program needs no hypothesis beyond `i < n`.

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

### B7. A request answered by a token of another declared former

LUS4020, `b` and `a`. tokens.md, The address: "A candidate whose argument
has another former [...] does not answer", and theory.md, A declared
former: "a declared former is an `external` that gives a sort". Read:
`data_member` (`token_requests.rs`) counts only a member whose declaration
gives `Data` as a former, so two calls of two declared formers are in
doubt, and a doubt answers. The fix is known: an `external` that gives a
sort is a former there.

```
external F: function (n: Natural) -> free Type;
external G: function (n: Natural) -> free Type;
external Tok: function (T: Type) -> tracked Type;
external take: tracked function (n: Natural = _, t: Tok(F(n)) = _) -> Unit;
f = tracked function (a: Tok(F(1)), b: Tok(G(1))) -> (b: Tok(G(1))) { take(); (b = b) };   // LUS4020
```

### B8. `decide(_)` whose `_` the type expected fixes

LUS2002 at the `_`, where syntax.md, Unification, accepts it. Read: `P`
is read where a type is written, and the type of a bare `_` is an
unknown, so the walk keeps a `Step::Type` on that sort (`walk/entries.rs`,
`sort_waits`) and `decide` waits on its placeholder. The comparison that
fixes `P` solves the placeholder, but the step waits on the sort, which
nothing solves, and is not taken up. The fix is known: the step waits on
what the placeholder's solution fixes. `operators/decide_fixed_later.lus`
leaves `P` out of a call instead, whose sort is known.

```
f = function () -> Unit {
    c: Decision(Natural.Zero == .Zero) = decide(_);         // LUS2002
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

### B11. `luminus check` checks no file as a build

`luminus check --root std=library examples/arc_shared.lus` says LUS4018
at 61, and `examples/flag.lus` LUS4018 at 155, "no token in scope answers
`_`". The net accepts both, since it builds an example. Read: library.md,
`main`: "`main` is that of the root module, the file named on the command
line"; the command has no way to name it, and never calls
`Sources::build` (`luminus_cli/src/sources.rs`), which only the runner
calls. So `main` is entered under no `Mask` (`main_type.rs`), and what
asks for one finds none. The same holds of a device declared in a module
the root module reaches. The fix is known: a command, or an option of
`check`, that names the root of a build. A backend needs it first.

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

## Messages and warnings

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

### C3. LUS2057 at a value cast along a contradiction

"a `ghost function` does not take a value used once" at `y`, with the fix
`ghost y`. The program writes no `ghost function`: the function the
warning reads is the family of the cast that the checker writes, a type
former over a binder of `Small(5)`, which theory.md, The class, says
counts nothing. A binder no program wrote has no mark to fix. The fix is
known: the warning reads only binders a program wrote.

```
external Any: function (T: Type, value: T) -> ghost Type;
external Small: function (n: Natural) -> tracked Type;
cast = function (n: Natural, h: n < n, a: ghost Small(5), b: ghost Small(5),
    y: Any(Small(5), a)) -> Any(Small(5), b) { y };         // LUS2057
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
leaves `Small` alone. The compiler says LUS3005. The text says which
sentence wins. Beside it, `Plain(Array(Tok, 3))`, cells of no byte, is
LUS3001 at the hole where the sentence "an array of one whose cells have
a byte" gives LUS3005.

```
(Plain) = std.bytes;
Tok = linear type { Tok };
no_byte_cells = function () -> Plain(Array(Tok, 3)) { _ };           // LUS3001
Sized = type (n: Natural) { Small(x: u8): Self(0), Large(y: u16): Self(1) };
indexed = function () -> Plain(Sized(0)) { _ };                      // LUS3005
```

### D3. A candidate whose argument is a `match` that waits

`library/arc.lus`, `drop`: `one_less` asks `seen: At(Seen(block.count.pointer,
id, mine), here)` with `id` open, and two tokens answer, `At(Seen(...))`
and `At(TurnOf(...))`, whose `TurnOf` is a `match` on `count_rule(after)`
that waits. tokens.md, The search: "one that unification cannot tell yet,
as a call that waits, answers as well", so the library names the `Seen` it
means (`seen = seen_written`). The text could decide instead that a
candidate whose argument is a `match` that waits, every branch of which
has another former, does not answer. Nothing fails as written.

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
to their binders for five holes. Not read further.

### E3. A part asked of several pieces, compared by `q <= p`

Where several pieces are held and a request fixes its part, each piece is
compared by the two decided goals of `part_compared` (`moves.rs`), equal
and then below, so that two that each answer are LUS4020. Where a piece
is short, the goal below fails, and a failed goal of decided arithmetic
over fractions costs over half a billion instructions. `library/arc.lus`
costs 42.5G with the base, where the single equality cost 33.0G. Not read
further.

### E4. One copy per instance of a type argument that mentions a variable

The copy a call demands is keyed by its values as they stand, by
conversion (`luminus_rules`, `copies.rs`, `walked_before`), so two calls
that differ only in a variable of the program a `Type` argument mentions
are two copies, each walked once, with the same verdict: what is said does
not change, the walks do. The demand is made in the replay of the count
(`replay/compiled.rs`, `demanded`), below the writer, and no layer there
writes a value over new variables. What it needs: the walk of the copies
keys each copy by its values written over a binder for each such
variable in the order met, which interning makes one term for one shape,
and walks it at a new variable for each. A cache keyed by a copy meets
the same question.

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
