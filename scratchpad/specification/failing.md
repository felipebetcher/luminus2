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
| B19 | A loop given as an argument of a call | LUS9003, "the checker gave a rule a part walked in another place" | not read | unknown | needs reading | neither |
| B20 | A loop bound with no type inside a block or a loop, its type fixed by what follows | LUS9003 at `decision.rs:407` in a block; LUS4018 in a loop | not read | unknown | needs reading | neither |
| B2 | M2: an entry that waits for its type and holds a call | LUS4008; now with a program | read: the place of the search for `read = _` holds its moves, so `settle_reserved` makes the whole place a new value | 3 to 5 files, 200 lines or more | the first design built and proved wrong (a part known alone leaves a later part typed by the name); designed again in the entry: the name's projections compute from a value kept on its node, as a field left to a call | a cache: the answer follows when an unknown is solved |
| B3 | R: a record opened into names before a loop that reads it whole | LUS4018, the same | read: `loops/handed.rs`, `handed_locals` | 2 files, about 100 lines | needs a design | neither |
| B6 | A token at a range whose count is the one asked only by arithmetic | LUS4001 after a cut, LUS4008 with none | read: `sliced.rs`, `cut_by`, and `request.rs`, `decided`: no equation of two addresses of two types | 4 or 5 files, past 400 lines by the reading | designed (`b6-design.md`); waits on B15 | neither |
| B9 | A turn that ticks a log of the program's own monoid, then `spend` | LUS2001, the same | read in part: `log_entries.rs`, `as_join` | 2 or 3 files, unknown | needs a design | a cache: one term, two values by when it was evaluated |
| B15 | `(e, .Reflexivity)` given where the equality of two such tuples is asked | LUS9003 at `writes.rs:512` | read: `fields_row` casts a field with no proof, which `construct` writes back through `written_back` | 5 files, 300 to 500 lines | the design of F.8 proved wrong: the proof is an `ap` whose family no rule can make; designed again below | neither |
| C1 | What reads the value of a definition that failed | LUS2001 said beside the failure | read: a failed definition is written as an `external` | about 20 files, the matches on `Declaration` unchanged | designed: the evidence of the failure in the declaration, read where a difference or a refutation would be said | neither |
| C5 | A value whose type waits, a token in scope at its meeting, and a later statement that asks the token | LUS4018 there, where the text says LUS2025 or LUS2002 of the value first | probed: the token waits at the meeting of the value until its type is known | unknown | needs reading | neither |
| C6 | A `match` on a comparison of two numbers with no type, given to a `break` | LUS9003, "this reads what is not known yet", where the text says LUS2002 | not read | unknown | needs reading | neither |
| C7 | A request in a loop's body that asks the index at a log as it was at the entry, where a call of the loop adds to the log | LUS2001 at the call that adds | read: the end of the request's statement keeps the part (`kept_where_requests_wait`); a request left to wait breaks the reading of the next call's path (probed) | 3 files or more | needs a design | neither |
| D1 | `Gate(k)`, a type empty only by cases | LUS4023 | read: rule 5 of `g` waits on the entry `n` of `stop`, which only the last step of unification fixes; the meeting reads a rule 5 that waits as "reached" (`meeting.rs`, `ended_since`) | `meeting.rs`, `decision.rs` | the meeting's decision must wait on an end's reach, inside the decision; pressing the unknown at the end was built and refused other programs | neither |
| D4 | A shell that crosses a meeting, its `taken` naming a token that crosses before it | LUS4018 at the mend after it | the text decided (syntax.md, Where paths meet, Parts that differ): the part is the token as it leaves, what leaves a telescope | `crossing.rs` and `decision.rs`, the tuple of the meeting a telescope over what crosses | needs a design | neither |
| E1 | `examples/lanes.lus` and `examples/tagged.lus` under the plain tuning | LUS9002, the budget `steps` | the shortcuts carry the count | unknown | needs a design | a cache: a budget passed depends on the work a shortcut saves |
| E2 | `region_operations.lus` and `an_address_moved_back...` cost the most | 4.3G and 64.6G as written | read in part: a neutral opened again at each comparison | unknown | needs a design | a cache, as E1 |
| E3 | A part asked of several pieces, compared by `q <= p` | `arc.lus` 42.5G | not read | unknown | needs reading | neither |
| E5 | The log of reads grows inside one statement, and no budget sees it | LUS9002 at `steps`, 752 MB held, 266 MB of it the log | read and measured: `Readings::refined_reads` grows at each answer kept and replayed (`State::waits`), emptied only at a statement's end | `readings.rs`, the log | the budget of bytes made was built and measured: it does not part the program from the suite | a cache: what is held |
| F1 | U11: moves taken up that wait again inside their place | no program | read | unknown | needs a design | neither |
| F2 | X: writers that announced the subject after the part | no program, before the fix or after | read | done | fixed at each writer | neither |
| F3 | D: a call judged at its site that names a binder the goal opens | no program | read | unknown | needs a design | neither |
| F4 | A `match` decided before a `type` it reads through a field is written | LUS2014 where the text accepts | probed: the type declared ahead is a neutral, read as `Shape::Waiting`, a final `Waits` | `walk.rs`, `matching.rs`, a count obligation | designed in the entry | neither |
| F5 | `merged` reads `natural_sum` as offered | no program | read | small | a run without the role grows unbounded first | neither |
| F6 | A part walked later read where it is placed | no program | read | unknown | needs a design | a cache: the order of the log |
| G1 | The marks of an attempt still written by hand | no program fails | read | unknown | needs a design | neither |
| G2 | The layers of the rules after the ports | no program fails | read | unknown | needs a design | neither |
| G3 | What an order of the work still reaches | no program fails | read | unknown | needs a design | a cache: an answer read "no" of an unknown |

## Refused where the text accepts

### B2. M2: an entry that waits for its type and holds a call

LUS4008 at the end of `f`, at `(value = pair.a)`. With `S = Half, R =
Summed` written it passes, and so it does with `values = pair.a.pointer`.
A part kept with a place (`waiting.rs`, `reserve_place`) whose block runs
a call is a new value where it is taken up (`writes.rs`,
`settle_reserved`), where syntax.md, Unification, reads "a term over names
in scope": so `back.values` is not known to be `pass(pair.a.pointer)`, and
the token given back is in doubt. The answer then follows when `S` is
solved, which a cache that solves it earlier would change.

Read further. The place is kept for the step of the search for tokens
that fills `read = _` (`waiting.rs`, `postponed`, then `reserve_place`
with the text of the entry): with `Half` of no token field, or with no
call in the entry, no place is reserved and the program passes. Its block
(`place_written`) holds the step's term and the moves that took the
access of `pair.a` out of `pair`, calls that are no term, so the walk of
the block gives `Verdict::NoTerm`, and `settle_reserved` gives the
reserved name no value: `place.0`, the name the entry stands as, is a new
value, and so are all its fields. Where `S` is written the same moves are
bound in front of the statement, and the entry is the tuple `(values =
pass(pair.a.pointer), item = .., read = m)` over names in scope.

The design written first proved wrong. Built, it gives the step's term
apart from the moves (`place_written`: what was typed since `began`,
the moves held by the block's sequence, is the term's own; its verdict
is `Term`), the value of that term, and the parts of it that stand in
the scope of the reserved unknown, each written there by quote: here
`values = pass(pair.0.pointer)` and `item = pair.a`, and `read`, the
token the moves gave, a local of the block. The first name the
statement is opened into was given the tuple of those and `name.0.read`,
and the unknown the tuple as a term. The `.Error` branch is then LUS4008
at `(values) = back`: the type of `name.0.read` is read off the type of
the name, `Access(name.0.values, name.0.item)`, and `name.0.values` is
not `pass(pair.0.pointer)`. A part of a telescope is not known alone
while a later part's type reads the earlier one through the name: the
term written for the unknown is ill typed for the same reason. The
forced value of the block is no source either: it is the block
evaluated again, and a call that is no term comes back in it as a call
(`loops/fill.lus`, LUS4021).

The design that follows, from `equation.rs` (a field its equation
leaves to the call, Lean's caches of the weak head by the term): the
name stays one value with no value, and its projections compute. The
node of the name keeps the known value beside it, as the cell of a call
keeps what its equation computed (`kept_value`): a tuple whose parts are
those of the step's term that stand in scope, and `name.0.read` where a
part reads what the block bound. A projection of the name, as weak head
meets it (`spine.rs`, `compared_step`), is that part; one left to the
name stays as it is (`left_to_call`). So `name.0.values` converts with
`pass(pair.0.pointer)`, the type of `name.0.read` reads it, and the term
of the unknown stays the name. It needs a kept value on a local's node
in `luminus_values`, read by the step of a projection in
`luminus_rules_conversion`, and `place_written` to give the step's
term apart from the moves, as built. Not built.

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

### B19. A loop given as an argument of a call

LUS9003, "the checker gave a rule a part walked in another place", at
the definition. The text accepts it: a loop that holds no call of a loop
around it may stand where any value stands (values.md, `loop`, Where a
call stands), and an argument is checked against the binder's type.
Inside a block given as the argument it is the same. Not read.

```
(Pointer, Access) = std.memory;
idu = function (x: Unit) -> Unit { x };
kept = function (at: Pointer(u64), v: ghost u64, whole: Access(at, v)) -> (whole: Access(at, v)) {
    u: Unit = idu(x = loop inner { inner.break(.()) });   // LUS9003
    (whole = _)
};
```

### B20. A loop bound with no type, its type fixed by what follows

values.md, `loop`, Exits: "With none expected it is an unknown made
outside the loop", which what follows may fix, as `y: u64 = x` does at
the top of a body, where it passes. Inside a block it is LUS9003, "what
the compiler reads at `luminus_checker/src/meetings/decision.rs:407` is
malformed"; inside a loop whose `break` takes the value, LUS4018 at the
token after them. Not read.

```
(Pointer, Access) = std.memory;
in_a_block = function (at: Pointer(u64), v: ghost u64, whole: Access(at, v)) -> (whole: Access(at, v)) {
    u: Unit = { x = loop inner { inner.break(.()) }; x };   // LUS9003
    (whole = _)
};
in_a_loop = function (at: Pointer(u64), v: ghost u64, whole: Access(at, v)) -> (whole: Access(at, v)) {
    u: Unit = loop outer { x = loop inner { inner.break(.()) }; outer.break(x) };
    (whole = _)   // LUS4018
};
```

### F4. A `match` decided before a `type` it reads through a field is written

```
Later: Type;
Holder = type { Holds(later: Later) };
Pair = (h: Holder, why: match h { });                     // LUS2014
Later = type { Never(gone: Empty), Odd(pair: Pair) };
```

The text accepts it. Once the block is whole, `Never` is never built (an
`Empty` field), and `Odd` holds `Pair`, which holds `Holder`, which holds
`Later` again: rule 5 takes the least fixed point, so no constructor of
`Later` can be built, `Holds` is never built, and the `match` needs no
branch. With `Kept(byte: u8)` in place of `Never` it is LUS2014, rightly.

`Later`'s definition reads `Pair`, so `Pair` is checked before `Later`
is written. There `Later` is a neutral, a definition declared ahead
whose cycle is not whole, and the walk reads it as `Shape::Waiting`
(`walk.rs`, `shape_of`): rule 5 answers `Waits` with nothing noted, a
final answer, and coverage reads it as "needs its branch"
(`matching.rs`, `enter_constructor`). Only a rigid of a member declared
ahead is `Shape::Ahead`, which notes `Least`. Where the program
mentions `Later` only in bodies, or after it is written, the `match` is
checked after `Later`, and the answer is the text's.

The design, as the class of a `type` does where it read a `type` that
lacks constructors (`declarations.rs`, `former_ends`, `former_owed`):

- The walk reads a neutral whose head is a member of the block in work
  declared ahead and not yet written as `Shape::Ahead`, as a rigid of
  one: `known_by_type_alone` notes `Least`, and an answer that read it
  is not final.
- Coverage asks rule 5 of a constructor with no branch inside
  `answered` (`layer.rs`). `Final(Never)` needs no branch, `Final(_)`
  needs one, as now. `NotFinal(_)` is a branch owed: the constructor
  is left out of the `match` as one never built, and the count keeps
  an obligation at the `match`, the former, the constructor and its
  arguments, which `judge_whole` asks again where the block is whole.
  There `Never` holds the `match`, and anything else is LUS2014 at it.
- So nothing is admitted on a guess: the block is refused at its end
  where the branch was owed, and the `match` waits for the block as
  any decision that read a member declared ahead does.

The tests: the program above, accepted; with `Kept(byte: u8)`, LUS2014
at the `match`.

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
equalities of the fields before each, and each field's cast is along a
proof a term says. F.8 was designed so, in 3 files of conversion and of
the values, and that design proved wrong in where the proof comes from.
The proof that the field's type under the left side's fields is the one
under the right side's is `ap` of a family, a function of one binder, the
tuple of the fields before it, to the field's type there, at the tuple
of the equalities given before (theory.md, Equality). No rule can make
that family: a value that is a function is a closure over a term, and no
term of any block is the field's type as a function of the fields before
it. A new form of value would be read by about 45 files, `copies/` among
them. What can make it is the quote, which writes the family as a term
of the block in work where it writes the cast: it binds the tuple, reads
the field's type with the fields read from it, and writes `ap` and the
cast. So the cast's node keeps where its proof comes from (the row, the
field, the equalities given before it) in place of no proof
(`luminus_values`, `nodes.rs`, `CastNode`, and what the collection of the
region traces); the row's type of a field is made where the telescope is
given the equalities before it (`equality.rs`, `fields_row`, and
`telescope.rs`, `parameter`); and the quote writes it (`quote.rs`). 5
files, 300 to 500 lines. `give_cast`, of two types of one shape, is not
covered: its part is over the binders of the first type, and the
equalities of the binders before are other parts of its row, not given
there.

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
beside the error of `bad`, and LUS3001 at a goal decided at `bad(w)`.
errors.md, What a run reports: "What needs more of a part that failed
than the type it declares, its value [...], rests on it and is not
checked." Read: a failed definition is written as an `external`
(`luminus_terms/src/builder.rs`, `assume`), which nothing tells from a
declaration, so a comparison that reads its call answers apart.

What rustc does (read: the dev guide, `diagnostics/error-guaranteed.md`
and `ty.md`, Type errors; `rustc_span/src/lib.rs`, `ErrorGuaranteed`;
`rustc_middle/src/ty/sty.rs`, `Ty::new_error`; `rustc_type_ir/src/relate.rs`,
the arm of `ty::Error`; `visit.rs`, `references_error`;
`typeck_results.rs`, `tainted_by_errors`; `mir/interpret/error.rs`,
`ErrorHandled::Reported`). `ErrorGuaranteed` is zero-sized and made only
where a diagnostic is emitted. `TyKind::Error` holds one, so it is made
only from one. Relating it with any type succeeds. A flag of each type
says in O(1) whether it references an error, and whoever would report asks
it. A body that read an error is tainted, and what reads its result takes
`Reported` and says nothing.

The design. Taken: the evidence. `Failed`, zero-sized, made only where a
member is failed (`TermBuilder::fail`, which the block's recovery calls
once the error is said), held by the member's declaration
(`External { failed }`). Taken: the flag. A value stuck on such a member
is told in O(1) by the head its spine holds (`State::stuck_on_failure`).
Not taken: relating it as one. Built and refused under a `match`: a rule
asked whether `bad(w) < 1` is a sort, the yes flowed into the rule, and
LUS2001 came of it. rustc covers that by an error type that spreads to
every result. Here the answer stays no, and the evidence goes with it.
`No` holds it, and the readings note it, so a difference an outer reading
makes holds it too. `Differ` carries it to the refusal, and a refutation
holds it where an atom it read is stuck on such a member. Whoever would say
the difference or the refutation says nothing and stops `Reported`. It
notes the evidence in what the block said (`Said::rests_on_failure`, on
`ErrorsSaid`), so the block is not admitted, as a tainted body. The
admission already refuses a block that reads one not admitted.

Why 21 files: they match on `Declaration`, each to ask a member what it
is: its type, whether it unfolds, the C boundary, its polarities, the
count, freezing and bytes, the printer, the roles. One place serves: the
failure is a field of `External` and not a variant. Every reader that
takes the member at its type, as errors.md takes a failed definition,
reads it as before. Only the maker, the bytes, the one maker of a
difference and the driver read the field.

```
bad = function (w: u64) -> Natural { .Nil };
uses = function (w: u64) -> Unit {
    same: Equal(bad(w = w), 1) = .Reflexivity;              // LUS2001
    .()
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
wait for it". Bound as a statement, the same `match` says LUS2002, "the
comparison `<` says nothing of its operands" (values.md, Operators), as
the text does. Not read.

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

### E5. The log of reads grows inside one statement

```
Again = ghost type (n: Natural) { (small: n < 3, rest: function (more: n < 4) -> Self(n)) };
again = function (n: Natural, small: n < 2) -> Again(n) { _ };       // LUS9002
```

LUS9002 at `steps` after 978G instructions, holding 752 MB. The search
for the hole nests one level for each `rest` (`goal.rs`, `part_asked`,
`under_binders`; `one_constructor.rs`), each under one more hypothesis,
so the loop check of the deciders (`in_work.rs`, `asked_further_out`)
never meets it.

Measured, with the program run under `MallocStackLogging` and the
bytes counted where they are made:

- The nodes of the region the definition made are 19 MB, and the region
  holds 19.6 MB when `steps` runs out. The region does not grow outside
  a run.
- What grows is one `Vec`, doubling past 512 MB: `Readings::refined_reads`
  (`luminus_values`, `readings.rs`), with `met` beside it. Each answer a
  memo keeps and gives again (`State::waits`, `Readings::answer`) writes
  again what it read (`read_refinement`, `passed_a_variable`,
  `met.extend`), and only the end of a statement empties the two
  (`forget_met`). `note_read` drops a read only where it repeats the
  last one. The search of one hole is one statement, so the log grows
  with each answer given again: 266 MB of it when `steps` runs out.

The design asked was a budget of the bytes the region made since the
definition began, counted at each node made and compared where a step
is spent. It was built: a count at each of the 17 makers of
`nodes/tables.rs`, at `reserve` and `magnitude`, and at each push of the
four logs of `readings.rs`, never lowered by a collection or a
take-back, set where a definition begins (`State::within`) and set
aside with the steps (`steps_aside`). It does not refuse the program by
name: the largest count of one definition of the quick run as written
is 222 MB, and this program has made 266 MB when `steps` refuses it.
The plain tuning makes more than as written (E2), so no default lies
between the two. The code was taken back.

From Lean (`reference/repos/lean4`): the heartbeat
(`src/Lean/CoreM.lean`, `maxHeartbeats`) is the count of small
allocations since the command began, compared at `checkSystem` points
against the start (`initHeartbeats`). The kernel sets its own bound for
each declaration (`src/kernel/environment.cpp`, `lean_add_decl`,
`scope_max_heartbeat`). `withRestoreOrSaveFull` hands back what a
reused attempt spent, as `steps_aside` does here. Equality adds its
own heartbeats in batches where it compares and allocates nothing
(`src/kernel/expr_eq_fn.cpp`). Taken: a count of what was made, never
of what is held, so a collection moves no answer; one bound for each
definition; the comparison where a budget already counts. Left:
`max_memory` (`src/Lean/Shell.lean`), a bound on resident memory,
whose answer follows when the allocator gave memory back.

What is left is the structure of the log. A reading asks only which
refinements, unknowns and passes were read since it began, a set, and
the log holds each read once for each time it was read. A read already
noted since the innermost reading open began need not be noted again:
every reading open began at or before that one, so none misses it, and
the log is then bounded by what is distinct inside each reading
open, a set kept for the innermost one. That
is a change of `readings.rs` alone (`note_read`, and `met` likewise).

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
  needs the role. It reads an address with no node in hand, so nothing
  says where. Tried: a `std` with only `natural_sum` taken out, as
  `without_role` (`command.rs`) makes one, and `x: u8 = 1;` over it: a
  number is then read in unary, one level of `read_number` for each
  `Successor` (`polynomials.rs`, `read_number_once`), nested on the
  growing stack. The process holds 4.2 GB after a minute. That is no
  growth of the region, and the budget of bytes made of E5 did not stop
  it. The other reads are closed: the fuel, a
  proof of bytes, the contradiction, a default branch's hypothesis and
  the entry of `main` say LUS1004 (`command.rs`, `a_measure_needs_the_fuel`
  and the three after it). `ToBytes` and `Full` are read by the head of
  the goal itself, so a run that plays neither has no such goal.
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
