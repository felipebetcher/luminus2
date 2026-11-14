# Map 2: `language/syntax.md`, Functions to the end, at `main` 0023f25

These are the rules of the part as the text states them now, against the
built compiler, which has not changed since `map.md`. A rule the rewrite left
as it was keeps its state from `map.md`. A rule that changed or is new was
judged again with the programs in `p2/`. Each program passes when its rule is
built: it is accepted, or refused with the marked code (`tests/CLAUDE.md`).
`p2/modules_root_clash` and `p2/modules_no_roles` are tests of several files
that list their roots, written to stand in `tests/modules/`.

Only the rows that are not `whole` are listed.

| Rule | State | What is missing | Program | Mechanism |
|---|---|---|---|---|
| Functions: `function () { body }` with no binder and no `->`, where nothing is expected, is a function with no value | part | With binders it stands. With none it is LUS2002, read as a lambda. | p2/fn_no_binders.lus | own |
| Functions, A function with no value: where a function type is expected, it has the kind of that type | none | `function (n: u64) { }` where `ghost function (n: u64) -> Unit` is expected is LUS2001 | p2/fn_expected_kind.lus | own |
| Functions, Lambdas: a key is no variable; a lambda that runs may mention one | none | The capture of a `constant` binder is LUS4004 (`count.rs`: every capture not held `Ghost` faults) | p2/fn_key_capture.lus | own |
| Functions, Lambdas: a lambda for a tracked function type: its tokens are its binders, no outer token, result found at the end | none | It is read as an erased lambda: a tracked call in it is LUS4021, the outer token is visible to its search (LUS4020), and its result is not found (LUS4018) | p2/fn_tracked_lambda.lus | own |
| Functions, A lambda's environment: `Kept` left out is the tuple of the tokens the body uses, `kept` found by the search | none | Not built: the body's request finds no token (LUS4018) | p2/fn_environment.lus | 1.15 |
| Functions, What no lambda captures: an `In`, `Acquires`, `Releases` or a type with one, judged by `Objective` at `ghost`, an undecided part asked of `Capturable`, type positions no capture, in a lambda or a local function of any kind (LUS4028) | none | Nothing emits LUS4028: `CaptureOfFactNotObjective` is declared and never used | p2/fn_capture_fact.lus `runs`, `erased` | 1.2 |
| Functions, Capture by the result: an erased lambda whose result is objective captures anything; one that runs captures by the rules above | none | It rests on LUS4028, which is not built. `refutes` stands only because nothing is refused. | p2/fn_capture_fact.lus `refutes` | 1.2 |
| `match`, A branch that contradicts: a body left empty where the hypotheses contradict is a value of every type (Blocks points here) | none | It is LUS2012: the hypotheses are not read before LUS2012 (`expression.rs`, `no_value`) | p2/match_contradiction.lus | 1.9 |
| `match`, The hypotheses of a branch: `Equal` and `Empty` are those of their roles; a run where none plays them states no hypothesis | part | They are read by their declarations in `std.prelude`, not by a role | the declarations `#[role(equal)]` and `#[role(empty)]` on the prelude's `Equal` and `Empty` | 1.1 |
| `match`, A path that has ended: a value of a type with no buildable constructor, or one in a field, ends the path, and what is in scope at its end is excused | none | Nothing reads it: a token left at such an end is LUS4001. `exit` and `Exited` are not in `tests/std`. | p2/match_ended.lus | 1.12 |
| `match`, A match on an address | none | A `match` on `Pointer(T)` with `T` a `type` is LUS2013 | p2/match_address.lus | own |
| `match`, Tokens: where the scrutinee is a variable, a part the branches leave different is the `match` of the scrutinee over them, read back by a later `match` | part | Holds for a written local. For a token it is an erased value with no name, so a later `match` does not read the content back. | p2/match_read_back.lus | 1.10 |
| Blocks: a block with no value where a `T` is expected is `T` with every field found, a loop's exit included | part | Holds in a body and a branch. A loop's exit, where a field is a token whose index the loop opened, is LUS4018. | p2/meet_loop_exit.lus | 1.10 |
| Blocks, Writes: a top-level definition is never written (LUS2040); a name no scope binds is LUS1004 | part | A write to a name nothing binds is LUS2040, "a top-level definition is never written" | p2/block_write_unbound.lus | own |
| Blocks, A call that is no term: an action may be the head of a path, bound in front | part | The token in the rest of its result is not found after the statement (LUS4018), while a named local's field is | p2/meet_tokens_leave.lus `head_of_path` | 1.10 |
| Blocks, Where paths meet: a token in scope at a meeting leaves, whether a local named it or not | none | A token bound to a local of an inner block, or renamed in a branch, does not leave (LUS4018, LUS4023) | p2/meet_tokens_leave.lus | 1.10 |
| Blocks, Where paths meet: parts that differ are opened, every token alike, in any order; cycles open | part | One step against none stands (`tests/tokens/meetings.lus`). Two steps against one crash the kernel. | p2/meet_parts.lus | 1.10 |
| Blocks, Where paths meet, Logs: an index declared a log is carried as `F(operation(entry, t))` or `F(operation(t, entry))`; LUS2001 where `t` is not at that end | none | The attribute `log` does not parse (LUS0001 at `unit =`), and no meeting reads a log | p2/meet_log.lus | 1.10 |
| Blocks, Where paths meet, The trace: the `did` of `Effects(append(did, done))` is found by the same taking off | none | `Effects` declares no log, and `tests/std` has no `Effects` | the declaration `#[log(done, append, front, unit = …, associative = …)]` on `Effects` in `effects.lus` | 1.10 |
| Termination: code ends unless `unbounded`, and a turn of a loop that waits on a signal needs no measure | none | No turn that waits: there is no `Obligations`, signal or `Below` | the declarations of `Obligations`, `make_signal`, `set_signal`, `Below` and the role of the signals a loop waits on ([Waits](concurrency.md#waits)) | 1.14 |
| Termination, A measure: every definition that calls itself, at the top level or in a body, erased or not, gets an inferred measure where no list goes down; LUS5005 where none; LUS5001 only for the name used other than as a call | none | Only a loop and a function in a body get a measure. At the top level a recursion by a half is LUS5001, and `merge` is LUS5001 where it should be LUS5005. | p2/term_measure.lus | 1.18 |
| Termination, Fuel: a fuel is a value of the `Accessible` role | part | A written fuel works (`p/term_fuel.lus`); `Accessible` is read by its name in `std.prelude`, not by a role | the declaration `#[role(accessible)]` on the prelude's `Accessible` and its fuel | 1.1 |
| Termination, May not end: a mention is enough, a call is not needed | part | A mention given as an argument counts. One bound to a local, `f = wait;`, does not. | p2/term_mention.lus | own |
| Termination, May not end: a thread enters an `unbounded` loop, and calls its name, only while it owes nothing | none | No `Obligations` to read | the declarations of [Waits](concurrency.md#waits), as above | 1.14 |
| Modules, Roots and paths: a root named as a `public` name bare in every file is LUS1013 | none | Such a root is accepted, and it breaks `std/fixed_integers.lus` (`Natural.Successor` reads the root: LUS1002 at lines 94 and 97) | p2/modules_root_clash | 1.1 |
| Modules: the checker reads a definition of the library only through its role, and every module that declares a role is in every run | part | The checker reads `Natural`, `Equal`, `Accessible` and the rest by their names in `std.prelude`, and reaches `std.memory` only by an edge from a step of cells | the `#[role(…)]` declarations of `std` | 1.1 |
| Modules: `self` outside a `function`, and `Self` outside a `type`, are unknown (LUS1004) | part | Both are LUS9003, "the compiler does not read `self` outside the function of a definition yet" | p2/modules_self_outside.lus | own |
| Modules: a role a form needs that no declaration plays is LUS1004, naming the form | part | `Unit` and `.pointer` are LUS1004 naming the form. A list literal and an operator are LUS2002. | p2/modules_no_roles | 1.1 |
| Tuple types, Equality is structural: the same types in the same order, with the same marks | part | Names, order and defaults are as stated. The marks of fields are not compared: `(a: u64, b: u64)` and `(a: u64, b: ghost u64)` are one type. | p2/tuple_marks.lus | own |
| Tuple types, A tuple with no type to take: where several fields hold a local, the type names the first | part | The type still gains the equality field, so it does not convert with the type the text gives (LUS2001) | p2/tuple_holders.lus | own |
| `match`, Patterns; Functions, Lambdas; Tuple types, read by Application's One order and Names at a callee that runs: entries stand in the order of the declaration (LUS2058); in a tuple value or pattern of a type that runs each field is named, `name = e` or the bare name of a variable of that name (LUS2059); of a `ghost` type entries are read by place; a lambda names its binders freely, in order | none | Entries by name come in any order, and an unnamed entry is read by place where the type runs: each marked line of the program is accepted today. The accepted lines (a named swap, a `ghost` tuple by place, a lambda `function (right, left)`) already stand. | p2/names_in_place.lus | own |
| Tuple types, One entry: `(name)` names a field; a field that does not exist is LUS2011 | part | A name that is no field binds the first field by position, with no error | p2/tuple_one_entry.lus | own |
| Tuple types, One entry: a tuple type where a value is expected is LUS2023; a tuple value where a type is expected is LUS2036 | part | Both are refused as LUS2001 | p2/tuple_codes.lus | own |

## Counts

Of 129 rules: **whole 96**, **part 16**, **none 17**.

What changed since `map.md`:

- **Now whole.**
  - The general LUS2013 on a scrutinee's type (`p2/match_scrutinee_type.lus`).
  - A `ghost` binding that may not end is LUS5003, as the text now says.
  - A `constant` that reaches what may not end is LUS2029 (`p2/term_constant_stuck.lus`).
  - `.pointer` with no `std` is LUS1004 naming the form.
  - The removed rules on `_` and a left-out `linear` field: the compiler's LUS4001 is the general rule.
- **New, not built.** A lambda's environment, a path that has ended, logs, waits, the measure of every definition, the root clash, and the roles.
- **Moved out.** These rows belong to the maps of their new chapters:
  - the class and the marks of a function type, and the kinds of function (theory.md);
  - LUS5002 (values.md);
  - LUS4022 (tokens.md);
  - tuple layout (compilation.md);
  - the printing of errors (errors.md);
  - the grouping error and the reading of entries (Application, Grammar).

## Defects, to fix before anything is built

1. **A crash:** two branches that step a token by different counts panic the kernel at `equation.rs:126` (index out of bounds): `p2/meet_parts.lus`.
2. **An error of its own:** `self` outside a `function` and `Self` outside a `type` give LUS9003: `p2/modules_self_outside.lus`.
3. **A wrong acceptance:** a lambda captures a fact of a thread (`In`), and nothing refuses it, since LUS4028 is never emitted: `p2/fn_capture_fact.lus`.
4. **A wrong acceptance:** a local bound to what may not end is no mention, so an erased function reaches an `unbounded` loop: `p2/term_mention.lus`.
5. **A wrong acceptance:** two tuple types that differ by the mark of a field are one type: `p2/tuple_marks.lus`. The same holds of function types, whose row is now theory.md's.
6. **A wrong acceptance:** `(d) = t` with no field `d` binds the first field with no error: `p2/tuple_one_entry.lus`.
7. **A wrong acceptance:** a root named `Natural` is accepted and breaks the library's own files: `p2/modules_root_clash`.
8. **A wrong acceptance:** a tuple value or pattern of a type that runs with unnamed entries, or with the bare name of another field (LUS2059), and named entries out of the order of the declaration (LUS2058), are accepted: `p2/names_in_place.lus`.
