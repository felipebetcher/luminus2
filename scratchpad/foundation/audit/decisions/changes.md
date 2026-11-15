# What the rewrite changed in meaning

Every rule of `language/` whose meaning changed between `935fde6` and the
head of `main`: some program is now accepted, refused or read differently,
or must be written differently. A rule that only moved, merged with its
duplicate, or lost a passage that says how is not here; nor is a change of
error code alone (the list at the end).

- **Compiler today**: which text the built compiler follows, by a program
  run against it or by the maps `a1`…`a7/map2.md`. **old**, **new**,
  **neither**, or **not run** where no program could reach it today (the
  library has no `Obligations`, no `#[log]`, no backend).
- **Argued**: **yes** where the old text gave a reason for the old rule (a
  choice, not an accident of wording), with its reason.
- **Decision**: the place in `decisions.md`. **none** where no decision
  made the change.

The programs are in `changes/`, beside this file, one folder per part
of the comparison, and under `scratchpad/foundation/audit/`. Each part's
own table, `changes/<part>.md`, names the program of each of its rows;
run them from the root of the repository with
`compiler/target/debug/luminus check --root std=tests/std FILE`.

## Entries, names and syntax

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 1 | Entries of a call, constructor, tuple, pattern (`syntax.md`, Application) | Entries by name in any order; a bare name at a callee that runs fills the binder of its name, at an erased callee its place. `minimum(b = y, a = x)`, `minimum(x, y)`, `read(access, at)` against `(at, access)`, `.Some(x)`, the pattern `.(second, first) = p` are accepted. | One order: entries stand in the order of the declaration; a name never moves one (LUS2058). At a callee that runs each written binder is named, `name = e` or a bare name equal to the binder's (LUS2059 otherwise). At an erased callee by place: `join(b, a)` is `join(a = b, b = a)`. So `minimum(b = y, a = x)` is LUS2058, `minimum(x, y)` and `.Some(x)` LUS2059; `.Prepend(head, tail)` stays. A lambda names its binders freely. | new (unit 8: `tests/elaboration/entries_in_order.lus`, `entries_of_tuples.lus`) | no | 2.2, 7.9 (the user's rule) |
| 2 | Where an attribute stands | `#[inline]` before a `type`, a value or an erased function "has no effect": accepted. | Each attribute stands only where its entry says; elsewhere LUS1015. | old | no | 2.2 (`a1 r41`) |
| 3 | The attributes | Five: `inline`, `noinline`, `cold`, `tagged`, `budget`. `#[unfold_closed]` is LUS1014. | Also `role`, `instance`, `unfold_closed`, `polarity`, `property`, `reaches`, `log`, each with its place. | old | no | 1.19 |
| 4 | Number literals | Decimal digits only: `0x10` is a syntax error. | `0x` and hexadecimal digits and `_`: `0x4000_1000`. | old | no | 3.1, 6 |
| 5 | `function () { }` with nothing expected | A lambda: `f = function () { };` is LUS2002. | A function with no parameter and no value: accepted. | old | no | 2.2 (`a2 r16`) |
| 6 | A function with no `->` where a function type is expected | It runs, whatever is expected: `lemma: ghost function (n: u64) -> Unit = function (n: u64) { };` is LUS2001. | It has the kind of the type expected: the same line is accepted, the lambda erased. | old | no | 2.1, last row |
| 7 | Defaults | Checked at each call that leaves the binder out (LUS2022). | Checked once at the declaration (LUS2001 there). | new | no | 2.2 (`a1 r35`) |
| 8 | A forward declaration and a typed definition | Not stated: `a: u64; a: u64 = 2;` reads as LUS1006 and LUS1007. | The definition may write its type, which must convert with the declaration's: accepted. | old | no | 6 |
| 9 | A `type` written where nothing binds it | Not stated. | A former over the names it mentions; a label names it in its body; two alike are one type. | neither (LUS9003) | no | 2.3, 6 |
| 10 | A declared value of type `Empty` | `external stop: Empty;` is LUS2031. | Accepted, an assumption as any declaration. | old | no | 3.2 |
| 11 | A declared function that runs, with result `Empty` | False: "not declared to `Empty`, since its binders hold". | It never returns, as Rust's `-> !`. | new (the call ends its path) | **yes**: "since its binders hold" | 2.2 (`a1 r42`) |
| 12 | A `ghost` binding that may not end | It "still runs": `g: ghost u64 = forever();` accepted. | Erased, so LUS5003. A binding not written `ghost` still runs. | new | no | 2.2, 3.2 |
| 13 | A root named as a prelude name | `--root Natural=dir` allowed: the root at the head of a path, the prelude's elsewhere. | LUS1013, for every `public` name bare in every file. | old | no | 3.2, 2.3 |
| 14 | A tuple with no type to take, several holders of one local | The made type gains an erased field `Equal(b, a)`. | No such field; a program that wants it declares the type. | new (unit 8, `551873e`) | no | 3.2 (`a2 r63`, low) |
| 15 | One entry `(d) = t` with no field `d` | Read two ways: Tuple types said LUS2011, Application bound the first field. | LUS2011. | new (unit 8: LUS2011 where the fields have names) | no | 2.2 (`a2 r64`) |
| 16 | `.break` after what is not a loop | Not stated. | LUS2011, a field that does not exist. | neither (LUS9003) | no | 2.3 |

## Library, roles and instances

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 17 | How the checker reads the library | By the names `Natural`, `Equal`, `Accessible`, `Pointer`, `List`, `cast`… of `std.prelude` and `std.memory`; `std.memory` reached only where a file writes a step of cells; a program that views a cell as bytes imports `std.bytes` (LUS4018 otherwise). | By a role, `#[role(name)]` in a file under `std`; every module that declares a role is in every run; no import for what a program never names. A program that rebinds `Natural` does not change a literal. | new (unit 17: `tests/modules/roles/main.lus`) | no | 1.1, 3.1 |
| 18 | Instances and operators | The table of instances is fixed, and "a trait a program declares is never filled", "so an operator is never a hidden call". `a + b` or `minimum(a, b)` at a program's own type: LUS2001, the instance written by hand. | `#[instance]` beside a type or a trait fills the table (orphan rule; two are LUS1007): `minimum(a, b)` finds a program's instance. An operator stands where its operation is erased or one instruction, so `a + b` at a program's type stands where nothing runs and is LUS2016 where code runs; `==` outside the table where code runs is LUS2016. | old | **yes**: "an operator is never a hidden call", which the new rule keeps where code runs | 1.6, 3.1, 6, 7.5. Item 7.5 says `a + b` "stays limited to types where `+` is one instruction"; the text also lets it stand where nothing runs, which hides no call. |
| 19 | A private constructor inside its module | Never built by the search, in any file: LUS4018. | Built inside its module, never outside. | new | no | 3.1 |

## Types, classes and judgments

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 20 | Positivity of a declared former | Positive in every `Type` argument but where the library says otherwise: `Bad = ghost type { Make(n: Neg(Self)) }` over `external Neg` is accepted and proves `Empty`. | By its `#[polarity]` (`strict`, `positive`, `negative`, `unused`); a binder not named is mixed and `Self` there is LUS5004. | old (the hole is open) | no | 1.2, 3.2, 7.4 |
| 21 | Defaults of a declared `ghost` or `tracked` former | `Objective` holds of any declared `ghost` former; `depth` of a former is what its type arguments reach. | A property holds only where stated: `external Stamp: ghost Type` is no longer objective without `#[property(objective)]`, and a `tracked` former reaches nothing without `#[reaches]`, so a mask inside it is not seen. A former of class `free` or `linear` holds `Objective` and `Splits` through what the walk enters. | old | no | 1.2, 2.3 (data formers). **Not listed in section 7**: the library must declare these on `Invariant`, `Permanent`, `Stake`, `Trade` and the others, or programs that used them as objective are refused. |
| 22 | Which tokens split by part | A fixed list (`Access`, `Allocation`, `Stake`, `Device`, `Seen`, `Shell`, `A.Owned`); a program's `Lease(at, part)` held at 1 cannot give a half (LUS4019); a mend holds a token only if it is named or one of a second list. | Where the former has a `Fractional` instance; a token holds no more than its type where its former is declared one-value. A program's `Lease` with an instance splits. | old | no | 1.3, 3.1, 7.8 |
| 23 | Rule 5, a constructor never built | Never built only where a field's type has no constructor; one buildable constructor gives one value only of a value in the program: a `match` on `r: ghost Res` in code that runs is LUS4003. | Never built where a field's type has no buildable constructor, at any depth; one buildable constructor gives one value for every value, erased too: accepted. | new (unit 4: `tests/matching/one_buildable.lus`) | no | 1.12, 2.2 |
| 24 | A path that has ended | Only where it gives an `Exited`, by name. | Where it holds a value of any type with no buildable constructor: `stop` giving a program's `Gone = tracked type { }` ends the path and excuses its tokens. | new (unit 4: `tests/matching/path_ended.lus`, `match_ended.lus`) | no | 1.12 |
| 25 | A type with one value | Only `Unit` is left out of a call; a hole of type `Unit` is `.()`; LUS2053 warns on `= _` at `One = type { Only }`. | Any type of one value is left out, a hole of it is that value, and no warning. | new | no | 1.9, 3.1 |
| 26 | The result fields of a tracked function | Two sentences disagree; `pass = tracked function (w: Word, t: Token) -> (t: Token, a: Word, b: Word)` read as using `w` twice. | Its `free` fields are erased: accepted. | new (unit 5) | no | 2.2 |
| 27 | A field marked `tracked` over a `ghost type` | Not stated: the record is `ghost`, and the token is lost. | Used once, so the record is: `drop(h: Hold)` is LUS4001. | neither | no | 6 |
| 28 | The lowest level | Only the content of `Invariant`, by name. | A sort marked `lowest`: any declaration may ask it (LUS2006). | new (unit 5: `tests/levels/lowest.lus`) | no | 1.16 |
| 29 | `NoSize` | A goal of the arithmetic: a fact `NoSize(T)` does not answer for `(a: T, b: Tok)`. | A judgment of the walk: it does; failure is LUS3003. | old (LUS3001) | no | 1.2, 2.2 |

## Holes and equality

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 30 | A contradiction | An arithmetic goal needs `none: Empty = _;` where a `Not(Equal(t, t))` is in scope. | Any contradiction decides any hole: `meets` is accepted. | old | no | 1.9, 7.6 |
| 31 | Proof by cases | Only a refutation is split; "an equality is not split". | A goal stuck on a `match` is split: `Equal(next(next(next(c))), c) { _ }` is accepted. | old | no | 1.9, 7.6 |
| 32 | A disjunction | `Lexicographic` decided as one of its two cases: `a <= c, b < d` fails. | Decided as a disjunction: accepted; `Or` too. | old | no | 1.9, 7.6 |
| 33 | A hole of one constructor | Not stated. | That constructor, its fields holes: `(low: a <= b, high: b <= a) = _` and an indexed one. | part (the record yes, the indexed no) | no | 1.9 |
| 34 | Casts | Only along a `type`, a declared former or a stuck call, inside `Type` arguments only through a `type`, `Pointer` or `Array`: `b: G(n)` where `G(m)` is expected, `G` a variable, is LUS2001. | Along any function, at any depth. | old | no | 1.5, 7.7 |
| 35 | Fixed arguments of a request | Decided equality only for an address, a `Natural`, an `Integer`, a `Part`: `Count(a)` does not answer `Count(b)` with `a == b` at a `List`. | Every fixed argument, any type. | old (narrower still) | no | 1.5, 3.1 |
| 36 | The two procedures share equalities | Only atoms equal to atoms or closed values: `Equal(.Some(a), .Some(b + 1))` gives no `b < a`. | Every equality both see, after naming numbers: it does. | old | no | 1.5 |
| 37 | Inversion | Only `contents`, by name, "which is injective". | Any definition by `match` whose branches give distinct heads, by unification and by decided equality. | old | **yes**: "which is injective", of `contents` | 1.5, 2.1 |
| 38 | Conversion of numbers | `Natural` and `Integer` convert as linear forms. | `Part` and `Rational` too. | neither (even `Integer` is LUS2001) | no | 1.7, 2.3 |
| 39 | Views into the numbers | The equality of `FixedInteger` is that of `natural`/`integer`, by name. | Any type with a declared view. | old | no | 1.7 |
| 40 | Conditional rules of computation | A rule names every parameter in its left side, and has no condition (LUS2051). | A rule may take a condition, read by the decided procedures only. | old | no | 1.8 |
| 41 | `#[unfold_closed]` | `bitwise` and `to_bytes` held back by name. | Any definition written so. | old | no | 1.7 |
| 42 | Facts found by their type | Four facts by name: `Frozen`, `Invariant`, `Permanent`, `Exposed`; where several answer, the first. | Any declared former of sort `ghost Type`, `In` and a program's own included; two that do not convert are LUS4020. | new (by type); neither (two facts: LUS2002) | no | 1.4 |
| 43 | The five facts of the tokens | Hypotheses of a hole only where it speaks of what they speak of. | Hypotheses of every hole, so a contradictory state of tokens decides anything. | neither (none stated) | no | 2.3 |

## Memory and the search

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 45 | Two allocations | "Two addresses of two allocations are never equal." | Only two cells with a size; a cell of no size is at any address. | not run (the library already says so) | no | 2.2 |
| 46 | An address after its cell | Not stated. | Its number may be that of a cell made since. | not run | no | 6 |
| 47 | An index of a value in no place | `make()[0]` is LUS2038. | Bound to a cell for its statement: accepted. | new (unit 13: `tests/memory/paths.lus`) | no | 3.1 |
| 48 | Which binder has a cell | A local whose `.pointer` is taken, or whose type holds an `Array`. | Any binder (parameter, pattern field, loop variable) whose address is taken or that is indexed; an `Array` alone gives none. | new (unit 13: `tests/memory/binders.lus`) | no | 1.11 |
| 49 | Rebinding a local | `mutable x = e` "takes the type of the new value, whatever it is" (`memory.md`), against `syntax.md`. | The type of the local (LUS2001). | new | **yes**: "a local with no address is a value, with no cell to fit" | 2.2 |
| 50 | Naming an access | "A call never names an access." | A call need not, and may. | new | no | 2.2 |
| 51 | Which `match` makes a value a record | Any `match` that makes the type of `v` a record, one on its index too. | A `match` on `v` itself. | new (unit 37) | no | 2.2 (medium) |
| 52 | A field of a variant in a cell | At the constructor of the innermost `match` on any value of the cell's type. | Of a `match` on `p`, or on what its access states. | neither | no | 2.2 (medium) |
| 53 | The count of a local array | A closed term (a key: LUS6002). | A closed term or a key. | old (LUS2001) | no | 2.2, 3.1 |
| 54 | Mending several pieces of an array | Rows for one cell, two cells and a range. | Any number, each by its row in order of address. | neither | no | 1.8 (`a4 r47`) |
| 55 | Vectors | `[e; n]` builds none; a vector never crosses to C (`memory.md`, against `compilation.md`). | `[0; 4]` where a vector is expected is `splat(0)`; 8 and 16 bytes cross as the target's C vector. | neither | no | 3.1, 2.2 |
| 56 | A fixed part | Taken only as a difference of literals, a `part_sum` or `part_half`. | Wherever decided arithmetic proves `q <= p`, leaving `r` with `r + q == p`. | old (narrower still) | no | 3.1, 2.3 |
| 57 | An unknown in a request | Still unknown at the end of its statement: LUS2002. | Fixed by the one token that answers. | new | no | 2.2 |
| 58 | "Taken first" | Not said whether it repeats. | To a fixpoint. | neither (LUS4020) | no | 6 |
| 59 | Overlapping reads of an array in one call | Refused: the token would move twice. | Split by part, each half cut once: accepted. | not run | no | 2.2 (low-medium) |
| 60 | A binder held at `ghost` as a candidate | Not said. | No candidate (LUS4018). | new | no | 6 |
| 61 | A lambda's environment | `Kept` left out only for `make` and `create`, by name. | Any callee with that shape: `once(step = …)`. | neither | no | 1.15 |
| 62 | "Never stored" | `Mask`, `Opened`, `Blocking`, by name. | Any former declared `of_thread`. | old (not built) | no | 1.13 |

## Loops, termination and waits

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 63 | An inferred measure | A definition of the top level, alone or in a cycle, has none: `self(half(n))` there is LUS5001. | Every definition that calls itself, erased or not; a structural one unfolds as before. | old | **yes**: "a definition of the top level would have to be written as such a join point whether it needs one or not" | 1.18 (the user's), 7.17 |
| 64 | A loop inside an expression | A `match`, block or loop holding a call of a loop as an argument is LUS5006, "named as a local first, which says where it runs". | Bound in front of its statement in order: accepted. | new (unit 12, `b05f9be`) | **yes**: "it would run before the parts of the expression written before it" | 2.2, 3.2 |
| 65 | Tokens leave a block | Two texts: a token named inside a block leaves, or is LUS4001. | It leaves. | neither (LUS4018) | no | 1.10, 2.2 |
| 66 | Where paths meet; logs | The `Effects` is an exception by name, carried as `Effects(append(did, t))`; any other history token loses its history at a meeting. | One rule for every token; a former declares a log (`#[log]`, front or back), carried with `t` kept: `Tally` and an `ArrayList`'s items pass a loop. | neither | **yes**: "`append(did, t)` is in neither type, and two turns give one `append` only by `append_is_associative`" | 1.10, 2.3, 7.10 |
| 67 | Waits | No liveness; a wait asks the thread's `Blocking`, "so a signature says where a program may wait forever"; a deadlock is accepted. | `Obligations` and signals: a thread waits only below all it owes, so a wait out of order is refused, and every wait outside `unbounded` code returns under stated assumptions. `Blocking` goes. | old | **yes**, weakly: "so a signature says where a program may wait forever" | 1.14, 7.1 |
| 68 | A turn that waits | Before the rewrite: a loop spinning on a flag needs a measure or `unbounded`. As first rewritten: a turn either makes the measure go down or waits, observing an unset signal of its named set, and a waiting turn may then give the next turn **any** measure; its signal counts as owed for the rest of the turn. The program below is accepted, and a fair run of it never ends (`model/theories/waits/counterexample.v`, `rule_as_written_does_not_end`). | A turn that waits may give the next turn any measure **below the measure of the call that entered the loop**, in the one order of their cycle; a loop alone in its cycle has no bound; a call of an outer loop's name from an inner loop goes down; "counts as owed" is gone. The program below is refused at the second `wait()`: `budget + 1` is above `n`, the measure of the call `f(n)` that entered the loop. Proved: `no_fair_infinite_run` of `waits/termination.v`. | neither (no turn that waits is built: a loop with no measure is LUS5005) | no: the first form was rule (B) of session #842, derived and marked unproved | 1.14 rule 3 (session #964) |
| 69 | A server loop | A loop with no measure is `unbounded`. | Accepted where each turn does an observable event (`Observable`); a poll that fails is none, so a polling loop states a limit. | old | no | 1.14, 7.2 |
| 70 | `unbounded` and what a thread owes | A thread may enter one anywhere. | Only while it owes nothing. | old | no | 1.14 |
| 71 | A self-calling local function with a key | Its binders pass on unchanged (LUS6004): `self(n = 3)` reads as refused. | A cycle of one: `self(n = n + 1)` refused, `self(n = 3)` not. | neither | no | section 5 (`a3 r57`); the old sentence described the checker's function, so the old meaning is unsure |


### Row 68: the program of the counterexample

A definition that makes a signal, gives it to a thread that sets it, then
waits on it while it raises its loop's measure, and calls itself again from
the loop:

```
f = function (n: Natural) {
    signal = make_signal(level = (0, 0));          // f owes the signal
    spawn(run = function () { set_signal(signal) }, given = [signal]);
    budget: Natural = n;
    loop wait (signals: Waits([signal])) {
        match observe(signal) {
            .Unset {                                // a turn that waits
                mutable budget = budget + 1;
                wait()
            }
            .Set {
                .Successor(less) = budget else { .Zero { wait.break() } };
                f(n = less);                        // the loop calls f: one cycle
                mutable budget = less;
                wait()
            }
        }
    }
};
```

Its measures, in the order of the cycle of `f` and the loop: `(n, 1)` for
`f(n)` and `(budget, 0)` for a turn of the loop. Every call of the cycle goes
down. Only the turns that wait go up: from `(k, 0)` to `(k + 1, 0)` and
`(k + 2, 0)`, above `(k, 1)`, the measure of the call that entered the loop.
In a fair run each round makes a signal, waits on it twice while it is
unset, sees it set by the thread it spawned, and calls `f` again with a
budget larger than the one it began with, so the run never ends.

- **As first rewritten**: accepted, since a turn that waits had no bound.
- **Now**: the second `wait()` of a round, at `budget = n + 1`, is LUS5005:
  the turn after a wait must stay below `(n, 1)`. Written with
  `mutable budget = budget` in the turn that waits, or with no change, the
  program is accepted, and every run ends.

## Values and compilation

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 72 | Negation of a float | "The negation of `x` is `0 - x`", of any number. | Of a float it is `negation(x)`: `0.0 - 0.0` is `+0.0`. | neither | no | 2.2 |
| 73 | A string literal | The address of bytes "ending in a zero byte"; erased, the bytes with the zero. | The bytes written, the zero added at lowering; erased, no zero. `Frozen` holds for any bytes. | new (unit 9) | no | 2.2 (`text_frozen`). `library/memory.lus` still states the old form. |
| 74 | Function values to C | A declared function is never a function value (LUS6014); a code address does not cross to C (LUS6011): `qsort` with a comparator refused. | Every function value follows the C convention; a declared function as a value is the lambda that calls it. | new (accepted; the codes are raised nowhere) | no | 3.1, 2.3, 7.12 |
| 75 | Niches | Only from `NaturalLess` and `NaturalLessOrEqual` against a numeral, of a named `type`; "a tuple takes no niche from its proofs". | Any comparison with a closed number, a tuple too: `Option((value: u8, below: value < 200))` is 1 byte. | old (no backend) | no | 3.1, 7.13 |
| 76 | A type with no layout behind a `Pointer` | Refused "behind a `Pointer` too". | `Pointer(T)` is one word; only what needs `size(T)` lays `T` out. | neither | no | 2.2 |
| 77 | Exit status | Not zero with an error. | 1 with an error, 2 on a wrong use, 0 otherwise. | new | no | 6 |

## What the library found open (`7dfe977`)

Programs are in `scratchpad/foundation/audit/library/programs/`, run with
`--root std=library`. Each is refused today, some first by errors of the
library itself.

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 78 | The head of a token request (`tokens.md`, The search) | "A candidate answers a request when it has its type former": nothing says what answers a request typed by a type variable, `inner: P`, or by a former that is a field of a key, `A.Owned(...)`. | The head is what the type reduces to: a declared former, a `type`'s former, a type variable or a projection that does not reduce, compared by conversion. A `match` that waits has no head, and the program names the token. `token_typed_by_binder.lus`, `token_of_a_key_former.lus` and `token_head_not_former.lus` are accepted. | neither (LUS9003 "does not search for the token") | no | 2.3 (#965) |
| 79 | An argument of a request open in part | "The arguments the request leaves open … are found by unification": not said of an argument open only inside, `.Prepend(item, _)`, nor of one whose type names another. | Found by unifying the request with the candidate argument by argument, in order. `token_open_inside_argument.lus` and `token_open_type.lus` are accepted. | neither (LUS4018, LUS9003) | no | 2.3 (#965) |
| 80 | A lambda whose type names what a token of its statement fixes | Not said. | It waits for it, as any step waits on an unknown: `lambda_binder_from_token.lus`, whose lambda takes apart a `P` only the `kept` request fixes, is accepted. | neither (LUS2002) | no | 2.3 (#965) |
| 81 | `rep(pack(x))` at an open `T` | "where `layout` computes": unsettled at an open `T`. | `rep(x)` at every `T`, since `layout(Unaligned(T))` is `.Unaligned(layout(T))`: `rep_of_pack.lus` is accepted. | neither (LUS2001) | no | 2.3 (#965) |
| 82 | LUS2053 | Warns where the type "is no proposition, token or fact, no trait the table fills": `full: Full(content) = _` warns, at memory.lus 863 and 895 and seven other places of the library. | Warns only where no stage of What is left out answers the binder: no warning for a goal or a judgment a hole decides (`Full`, `Filled`, `NoMask`, `Plain`, `Valid`, `Kept`). | old (warns) | no | 2.3 (#965) |
| 83 | A path on an action, `give().made` | Not said whether the other `tracked` fields of `give()` come into scope or are lost (LUS4001). | They come into scope with no name, as from a pattern that leaves them out. | not run (no program yet) | no | 2.3 (#965) |

## Unit 7: the boundary with C

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 84 | The C symbol of an `external` (`syntax.md`, Declarations) | Letters, digits and `_`, not first a digit, else LUS0001: `external fstat: … = "fstat$INODE64";` is refused. | Any bytes but zero, at least one, else LUS0001: the same line is accepted (`tests/syntax/statements/external_symbol.lus`). | new (unit 7) | yes, for the new rule: "an object file ends a name at a zero byte and holds any other", and real symbols such as `fstat$INODE64` were refused | unit 7 (`58b9fbf`) |
| 85 | One C type for a symbol (`compilation.md`, Declared functions) | Several declarations of one symbol agree, and it has one C type: `Pointer(u8)` and `Pointer(u64)` for one binder are two C types, LUS6006. | What a pointer points at is no part of the C type, as C's `void *` shows: the two declarations agree. `Option(Pointer(T))` was already a `T *` that may be null, and now crosses so (`tests/externals/`). | new (unit 7) | yes, for the new rule: "it changes no call and no link" | unit 7 (`7b32c03`) |
| 86 | The C type of a binder whose layout waits on a type variable | Not said: the C prototype was read off the declaration, where `value: T` with `T: free Type` has none, so LUS6010, LUS6013 and LUS6006 were checked on nothing. | The C prototype is read at each instance a call reaches, its `Type` arguments and keys known; the three codes are checked there. `release(T = u64, …)` and `release(T = Pair, …)` of one symbol are LUS6006 at the second; a layout still stuck at the instance is LUS6002. | not built (unit 7 checks the declaration) | no | this list, after unit 7: a generic `external` is compiled per instance, as every generic definition is ([Instances](../../../language/compilation.md#instances)), so its C type is one per instance too |
| 87 | A variant after `...` | LUS6013, with the integers narrower than 32 bits, a `Byte` and an `f32`. | Not refused: a tuple or a variant is a C struct, which C does not promote, and crosses as the target passes a struct after `...`. | old (unit 7 built LUS6013 for it) | no | this list, after unit 7: LUS6013 is the refusal of a value C would promote, and C promotes no struct |

## Unit 6: a `type` that nothing binds

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 88 | Who owns a `type` that nothing binds (`syntax.md`, A `type` inside another value) | Not stated (row 9): such a type was a former over what it mentions, and two written alike were one type; nothing said which module may build or take apart its values, nor what `public` on its constructor means. | It belongs to no module: every module builds its values and takes them apart, so it holds no invariant, which a named `type` does; `public` before one of its constructors is LUS0005. The names of its constructors and fields are part of its shape. One that names a member of its own cycle, as the label of the `type` around it, is a type of that cycle. `tests/inductive/unbound.lus`: `Public = type { (inner: type { public A }) };` is LUS0005, `Differs`, with other constructor names, is another type (LUS2001), and `Rose` through its label is accepted. | new (unit 6) | yes, for the new rule: a type no module names has no module to keep an invariant, so a program that needs one names the type | unit 6 (`f31736a`) |

## Unit 3: the walk of a type and polarity

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 89 | `positive` in `#[polarity]` (`theory.md`, A declared former) | `positive` and `negative` read "as a function type holds its result and its binders": a former whose values hold the argument to the left of two arrows, `(T -> R) -> R`, could state it `positive`. | `positive` is strictly positive, as the result of a function type is: such a former does not state `positive`, and `Self` there is LUS5004. `tests/inductive/positivity.lus`, `positivity_errors.lus`. | new (unit 3) | yes, for the new rule: no result that such types are consistent with elimination into a sort is known (Coquand and Paulin, COLOG-88), and positivity rests on none | unit 3 (`790a07c`) |
| 90 | A type met again at other parameters, in the walk (`theory.md`, Cycles) | Read again, within the budgets of Limits: `Nest(T)` holding `Nest((T, T))` is expanded until a budget, and refused there. | Counts once where each argument that differs is a type with the same answer of the property as the one in its place; a mention made of the arguments above it, and a reach of `depth`, are still read again. `tests/usage/tracked_ghost_type.lus`, `tests/inductive/`. | new (unit 3) | yes, for the new rule: "no rule takes a type apart, so a field reads a type it is given through the same property alone" | unit 3 (`43ac872`) |
| 91 | A polarity the library states | An assumption with nothing beside it. | Each is paired with a lemma on the reading of its former in `model/README.md`, as each `external` is. | (the library and the model) | no | unit 3 (`790a07c`) |
| 92 | A function type into a type of one value (`theory.md`, Eta) | Not said: one walk answered it has one value (for eta), another that it has none (to build the value) (`s1 f1`). | It has one value, by eta; "has one value" is one property, read the same wherever it is asked. | new (unit 3) | no | unit 3; 1.2, 1.9 |

## A type that holds itself under a `positive` argument

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 94 | `Self` in an argument a former states `positive` (`syntax.md`, Positivity) | Accepted, "as in the result of a function type": a `type` that holds itself through the `Get` of a `Trade`, the shape the comment on `AtomicUpdate` in `library/trade.lus` describes, is a type of the program. | Refused, LUS5004, as in a `negative` or a mixed argument; `Self` stands in a `strict` argument and anywhere in an `unused` one. | new (unit 4, `9112398`) | yes, for the new rule: the model reads a type's meaning by a fixed point through fields (`chain_fix_unfold`), and `trade_reading_not_chain` shows `Get` does not go through a rising chain, so such a type has no reading in `model/`; nothing in the library is of that shape | this list, with #964: the refusal is "unproved", not "unsound". It lifts when `model/` reads a type that names itself by Iris's least fixed point (`bi_least_fixpoint`), which needs only that the reading keep entailment, as `trade_reading_mono_inner` shows of `Get` |

## Unit 8: entries in the order of the declaration

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 95 | A name in a list of entries (`syntax.md`, Application) | The order of the declaration (row 1) did not say what an entry after `name = e` fills, nor what a name for a binder already filled by place is. | A name moves the place on, never back: with `twin: ghost function (T: Type, a: T, b: T) -> T`, `twin(a = x, y)` is `twin(T = _, a = x, b = y)`, passing over a written binder that does not run. `pick(x, a = y, x)`, a name for a binder its place already filled, is LUS2055. `_` is an entry, so where the callee runs it is `name = _`. A pattern leaves out a field it does not want: `.Some`, `.(second = s)`, `(second)`. `tests/elaboration/entries_in_order.lus`. | new (unit 8) | no | unit 8 (`c1978f0`); 2.2, 7.9 |
| 96 | An implicit binder a lambda names (`syntax.md`, Lambdas) | Named anywhere in its list: `function (smaller, y = pair) { ... }`. | Named at its place in the order of its type: `function (y = pair, smaller) { ... }`; the old order is LUS2058. | new (unit 8) | no | unit 8 (`c1978f0`), the order of row 1 |
| 97 | A tuple whose fields have no names (`syntax.md`, Tuple types, One entry) | "With one entry the name always names a field", also where the fields have no names, as the equality of two types (`theory.md`, Equality). | Such a tuple is taken by place. | new (unit 8) | no | unit 8 (`c1978f0`) |

## Units 4 and 12: what can be built, and loops

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 98 | The type of a write `mutable x = e` (`syntax.md`, Blocks, Writes) | "a value of the type of the local it hides", read as it was written: in a loop that writes `n` and `items: Array(u64, n)`, the type of `items` names the `n` of its binding. | Inside a `loop` or a part that writes, that type reads the current value of each other name it writes, so the names written are a telescope: `mutable n = n + 1; mutable items = longer;` checks `items` at the new `n`. `tests/loops/telescope.lus`. | new (unit 12) | no | unit 12 (`fa87f30`); `values.md`, Written variables, already said it of a loop's head |
| 99 | A binding of a definition that may not end (`syntax.md`, Termination, May not end) | "A mention is enough, a call is not needed": not said whether `f = forever;` is a mention. | A binding of it to a local is one: the definition around may not end. `tests/loops/may_not_end.lus`. | new (unit 12) | no | unit 12 (`1267fdd`) |
| 100 | A value no constructor builds, as a contradiction (`proofs.md`, Decided holes, Contradiction) | The contradictions listed: an `Empty`, refuted arithmetic, two constructors made equal, a cycle, a difference that meets. A value in scope of a type with no buildable constructor (rule 5) was none of them. | Also a value in scope of a type no constructor of which can be built, refuted by the `match` on it, or on its field of such a type, down to a type of no constructor. `tests/matching/path_ended.lus`. | new (unit 4) | no | unit 4 (`079cf4d`); 1.12, 1.9 |

## Units 5, 9 and 17: the lowest sort, keys and roles

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 101 | The word `lowest` (`syntax.md`, Grammar and Tokens) | Not among the reserved words, and the grammar did not say where it stands. | A word only right before a mark, `lowest tracked Type`, where no name can stand, and a name anywhere else. `tests/levels/lowest.lus`. | new (unit 5) | no | unit 5 (`dfac9c2f`); 1.16 |
| 102 | A role declared wrong, twice, or read early (`library.md`, Roles) | "A wrong shape is an error there"; "two declarations of one role are an error". No code, and nothing said which module reads which roles. | A wrong shape, or a name that is no role, is LUS1015 at the attribute. Two declarations are LUS1007 at the later one, and the first in the order of the names of the modules, then of the statements, plays the role. A file no module of roles reaches reads every role; a module of roles, and a file it reaches, reads the roles of the modules it reaches, its own from the statement after the declaration. `tests/elaboration/attribute_role.lus`, `tests/modules/roles/main.lus`. | new (unit 17) | no | unit 17 (`1232d800`); 1.1 |
| 103 | A key given at a call of a tracked function (`values.md`, Keys) | Computed as `constant` computes at "a call of a counted callee", tracked functions included: a key argument there that is stuck is LUS2029. | Computed only at a call of a function that runs or a constructor; a tracked function emits no code, so a call of it is not compiled and its key argument is an erased argument as any. `tests/constants/key_at_erased_call.lus`. | new (unit 9) | no | unit 9 (`dfb4be1a`) |
| 104 | `checked_convert` on literals (`values.md`, What the checker evaluates) | Gives `.Some` or `.None`. | Gives `.Ok` or `.Error` with the refutation, as every checked form does. `tests/constants/checked_convert_literal.lus`. | new (unit 9) | no | unit 9 (`11fd52da`) |

## The section a diagnostic names

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 105 | Which sections a diagnostic names (`errors.md`) | "The sections of its rule": a diagnostic prints every section that writes its code, ten for LUS2001, and `rules` in JSON lists them all. | "`luminus codes` lists every code, with what it names and every section that writes it. A diagnostic names the one section whose rule the program broke at its place: the code of a type mismatch is written by ten sections, and an error names the one it was found by." `rules` in JSON is a list of one. | old (unit 22 prints them all) | no | this list, for the open point of unit 22: a pointer to ten sections points nowhere, and the full list has its one place in the table of codes |

## Unit 2: limits and what is not built

| # | Rule | Before | Now | Compiler | Argued | Decision |
|---|---|---|---|---|---|---|
| 93 | A pattern binding that takes a class of a quotient apart into data (`syntax.md`, A `match` on a quotient) | Refused with no code: "where the block gives data, the class is read by a `match`", and the compiler reported a fault. | The same binding is LUS2060. | new (unit 2) | no | unit 2 (`deae1c1`) |

## Only the code changed

The same programs are refused, under another code: a budget passed is
LUS9002 everywhere (LUS9003 for the facts of the arithmetic, LUS9005 for a
`constant` go); a wrong memory order is LUS3001 (LUS4026 goes); a lambda
binding one name twice is LUS1007 (LUS2009 for it goes); `(e)` is LUS0001;
the length of a local array that is not closed is LUS6002 where the
compiler says LUS2001; a form not built yet is LUS9004. After unit 2, a rule of computation whose
check passes a budget is LUS9002, where it was LUS2051, and a budget that
stops decided equality inside decided arithmetic is LUS9002, where the goal
was refused as LUS3001; `luminus check --budget NAME=N` sets a budget of the
run, which `errors.md`, Limits, already makes a setting of the run.

## What this shows

- Rows 1, 11, 18, 37, 49, 63, 64, 66 and 67 changed a rule the old text
  argued for. Of these, row 1 and row 63 were decided by the user; the
  others carry their argument in `decisions.md` (2.2, 1.6, 1.5, 1.10, 1.14).
- One change had no decision named for it and is not in section 7: row
  21 (the defaults of a declared `ghost` or `tracked` former), which units
  19 and 20 of the plan declare in the library. Row 18 is in section 7 in
  narrower words than the text. The rule that an element of filled
  contents is filled, lost in the rewrite, is back in `proofs.md`,
  `Filled`, as a rule the library states.
- Of the 104 rows, the compiler follows the old text in 34, the new in 43,
  neither in 20, part of the new in 1, 4 could not be run, and 1 is not
  built; row 91 is of the library and the model.
