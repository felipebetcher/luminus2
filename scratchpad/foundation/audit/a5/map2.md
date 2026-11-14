# Map 2: `tokens.md`, `concurrency.md`, `library.md` at the head of `main`

The text is the one at `9b54ade`, after #959's last pass. The compiler is
the same binary as for `map.md`. Each program is in `m2/`, marked as
`tests/CLAUDE.md` says: with no mark it is accepted once the rule is
built. `../run.sh m2/FILE` checks one with `--root std=tests/std`. A
program whose header says "library root" runs with
`--root std=library`. Where a rule needs a
declaration the library does not have yet, the Program column names it.

Only rows that are not `whole` are listed.

| Rule | State | What is missing | Program | Mechanism |
|---|---|---|---|---|
| tokens.md, Candidates and Opening: the fields of a `tracked` value whose type leaves one constructor by its indices | part | Only a type declared with one constructor is opened. Today: LUS4018. | m2/candidates_indexed.lus | 1.12 |
| tokens.md, Candidates and Opening: tokens in the contents of the accesses in scope, at any depth | part | Only one record deep is cut (`tokens.rs` `opened_content`). Today: LUS4018. | m2/candidates_deep_cell.lus | own |
| tokens.md, Building: built where the type leaves one constructor by its indices | part | `buildable` counts declared constructors. Today: LUS4018. | m2/build_indexed.lus | 1.12 |
| tokens.md, Facts: found by the fixed arguments, the address first, with open arguments unified | part | A fact is found only as a hypothesis with no unknown. Today: LUS2002 at each call. | m2/facts_open.lus | 1.4 |
| tokens.md, Facts: two facts that answer and do not convert are LUS4020 | part | The open argument is not unified, so the call stops at LUS2002 before the choice. | m2/facts_two.lus | 1.4 |
| tokens.md, The search: each fixed argument, of any type, is proved the same by conversion and then by decided equality | part | Only the address goes through decided equality. Other arguments use conversion alone. Today: LUS4018. | m2/search_equal.lus | 1.5 |
| tokens.md, The search: a fixed content is compared as any argument, and a failure is LUS3002 | part | Conversion only (`tokens.rs` `content_taken`). Today: LUS2001 at both calls. | m2/content_equal.lus | 1.5 |
| tokens.md, Where the search runs: a request that one candidate answers is taken first, repeating to a fixpoint | none | Requests are answered in binder order. Today: LUS4020. | m2/order_unique.lus | own |
| tokens.md, What a request takes: a fixed `q` is taken of a held `p` where `q <= p` is proved | part | Only literal differences and `part_sum` work. `1/3` of a `p` with `1/2 <= p` gives LUS4019, and `part_half(p)` gives LUS2001. | m2/part_inequality.lus | own |
| tokens.md, What a request takes: open requests at a field and at its record take a half each | none | The record request takes the whole access. Today: LUS4001. | m2/record_and_field.lus | own |
| tokens.md, What a request takes: LUS4019 says where each part went | part | The code is right, but the message names no part and no place. No test reads a message. | p/part_went.lus | own |
| tokens.md, The moves: each move is a call found through an instance of `Fractional`, `Forgettable` or `Freezable`, or of the cut, at the token's former | none | The moves are named (`split_part`, `join_part`, `forget`, `freeze`, `thaw`), and only `Access` splits. An `Allocation` asked at `1/2` gets LUS2001. | m2/allocation_split.lus; memory.lus needs the three traits and an `#[instance]` per former (`Access`, `Allocation`, `Stake`, `Device`, `Seen`) | 1.3 |
| tokens.md, The moves: a program's own token with a part splits as `Access` does | none | As above. | A `Lease(at, part)` with an `#[instance]` of `Fractional`, once memory.lus declares the trait | 1.3, 1.6 |
| tokens.md, The moves: a token holds no more than its type where its former is declared to have one value | none | Nothing reads such a declaration. | needs `#[property(one_value)]` on a former | 1.2, 1.12 |
| tokens.md, The moves and Cutting and mending: arrays cut by range and by cell; an address's steps to a cell, a range or bytes; a step inside a cell opens its content; overlapping open reads split by part first, then cut once | none | `Step` has only `Field`. There is no cut of an array. | memory.lus needs the range moves (`cut`, `mend`, `as_cell`, `as_array`, `at_offset`) as instances, which tests/std/memory.lus does not have yet | 1.3, 1.11 |
| tokens.md, Cutting and mending: a former whose cut by field has no shell (`Device`) | none | | device.lus needs its cut instance with no shell | 1.3 |
| tokens.md, An address that is a `match` | none | Today: LUS4008 on the chapter's own example. | m2/match_address.lus | own |
| tokens.md, What the checker knows: the five facts are hypotheses of every hole | none | No fact is stated. Today: LUS3001 for `p <= 1`, and for `Not(Equal(a, b))` of two whole accesses. | m2/checker_facts.lus; memory.lus needs the role of each fact | 1.1 |
| tokens.md, `Frozen`: the access `thaw` gives is cut as any access; `thaw` asks `Splits` | part | A cell is read through a `Frozen`, but a field is not (LUS4018). A failed `Splits` is LUS4018, not LUS4019. | m2/frozen_field.lus | 1.3 |
| tokens.md, Bytes: the moves to and from bytes, what each owes, a narrower cell, and no import | none | None of the moves exists. | bytes.lus needs its moves over cells, which tests/std/bytes.lus leaves out | 1.3, 1.1 |
| tokens.md, The table of instances: `#[instance]` in the module of the trait or of the former fills a binder, in any module | part | A fixed table serves the numbers of `std`. The attribute does not exist (LUS1014), so a program's own instance is never found. | m2/shown_instance.lus | 1.6, 1.19 |
| tokens.md, The table of instances: where the head is still open, the binder is filled at the end of the definition | part | It is refused at the end of the statement. Today: LUS2002. | m2/table_later.lus | 1.6 |
| tokens.md, Coherence: two declarations of one trait at one former in a module are an error | none | No `#[instance]` exists. The text gives this error no code. | m2/instance_twice.lus (unmarked until a code is given) | 1.6 |
| tokens.md, Operators: an operator that would be a hidden call is LUS2016, with a fix that writes the call | part | It is refused, but as LUS2001 with no fix. | m2/operator_hidden.lus | 1.6 |
| tokens.md, A function of a trait: one copy per instance, direct calls, `minimum` as one `min` instruction | none | There is no backend (`luminus_backend/src/lib.rs` is one line). | needs `luminus build` | own |
| tokens.md, A trait with a type in it: `state: A.State(instance)` is a token or a value by the key | none | `malloc` does not check, because its law `plain` (a `NoMask` hole) is not decided. | library/memory.lus:1503: LUS2002 today | 1.13 |
| concurrency.md, Invariants: the content is of sort `lowest tracked Type`; one that holds a type is LUS2006 | none | | m2/invariant_level.lus; invariant.lus needs `P: lowest tracked Type` | 1.16 |
| concurrency.md, An atomic invariant: one instruction while an `Opened` is held, one count, only tracked functions pass one on (LUS4024) | none | `Opened` is named nowhere in the elaborator, and LUS4024 is emitted nowhere. | m2/atomic_invariant.lus (library root) | own |
| concurrency.md, A sequential invariant: only the sequential instructions at `cells` (LUS4029); `.Local` asks nothing | none | LUS4029 is emitted nowhere. | needs a `.Sequential(cells)` invariant and the sequential instructions of atomic.lus as roles | own |
| concurrency.md, Masks: a former of its thread is never stored (LUS4025); `NoMask` decided by the walk | none | No property is read, and no LUS4025. A `NoMask(u64)` hole gives LUS2002. | m2/masks.lus (library root); `Mask`, `Opened` and `Obligations` need `#[property(of_thread)]` | 1.13, 1.2 |
| concurrency.md, the kept part is the environment of the lambda | part | `Kept` left out is not inferred (LUS2001). With `Kept` given, the body also sees the tokens outside (LUS4020). | m2/kept.lus (library root) | 1.15 |
| concurrency.md, Waits: `Obligations`, `spawn` splits it, `make_signal`, `set_signal`, levels | none | | threads.lus needs `Obligations`, `Signal`, `make_signal`, `set_signal`, and `spawn` and `join` over `Obligations` | 1.14 |
| concurrency.md, A wait: only on a signal `Below` every level owed | none | | as above, and `Below` | 1.14 |
| concurrency.md, A turn that waits needs no measure | none | `termination.rs` has no such measure. | as above, and the role "the signals a loop waits on" | 1.14 |
| concurrency.md, Orders: the order a key admits is a proposition of each instruction's type, failed as a hole | part | The mechanism works: a proposition that computes on a key and fails is refused. atomic.lus has no such proposition. The code is LUS3001, though the text links Decided equality. | m2/orders_hole.lus (marked LUS3001); atomic.lus needs `LoadOrder` and the rest | own |
| library.md: the `external`s of a program are C symbols | none | There is no backend. | needs `luminus build` | own |
| library.md, The target: `--target`, `std.target`, `build` and `run` | none | The CLI has only `check` and `codes`. Today: LUS1002 on `std.target`. | m2/target.lus | own |
| library.md, Files: the language rests on these files | part | With `--root std=library`, `logical.lus`, `memory.lus`, `atomic.lus`, `threads.lus` and `device.lus` do not check, and `stream.lus` did not parse at the first map. | `luminus check --root std=library library/FILE.lus` | own |
| library.md, Roles: `#[role(name)]` only under `std`, shape checked where declared, two declarations an error, a missing role LUS1004 naming the form, a name meaning the role whatever a file binds it to | none | Roles are read by spelling, from nine lookups (`library.rs`). The attribute does not exist (LUS1014). | m2/role_outside.lus (LUS1015 once built); the library needs `#[role]` on each role | 1.1, 1.19 |
| library.md, Roles: every module of roles is in every run, and a program imports nothing for a role it does not name | part | `writes_cells` guesses from the syntax. A type alias of `Array` gets LUS1004. | m2/role_module_unread.lus | 1.1 |
| library.md, `main`: one of three types, and a root module with no `main` (LUS6005) | none | LUS6005 is emitted nowhere. | m2/main_wrong.lus, m2/main_none.lus | own |
| library.md, `main`: a call of `main`, `self` in it, or its name as a value (LUS2041) | none | LUS2041 is emitted nowhere. | m2/main_wrong.lus | own |
| library.md, `main`: the tokens in scope from its first statement, and what may be left at its `}` | none | No stage reads `main`. | needs effects.lus and device.lus to check, and `Obligations` in threads.lus | own, 1.14 |
| library.md, The trace: a log, with the `_` of `Effects(append(_, done))` found at each exit | none | Today: LUS4018 at each result. | m2/trace.lus (library root); effects.lus needs `#[log(done, append, front, ...)]` on `Effects` | 1.10 |
| library.md, The trace: `Observable` decides which events are a turn's progress | none | | effects.lus needs the role `Observable` | 1.14 |
| library.md, The stack: `alloca` | none | `alloca` is not declared and named nowhere in the compiler. | memory.lus needs `alloca` with its role | 1.1 |

## Count

| State | Rules |
|---|---|
| whole | 33 |
| part | 17 |
| none | 29 |
| total | 79 |

The total falls from 86 in `map.md`. Copyable data, returning a token,
lambdas, actions, Where paths meet, `Splits`, the cut and mend by field,
the `Frozen` of strings, and the library's own descriptions moved out of
these files. Waits, Roles, the table of instances, coherence and the
`Observable` events came in.

Rules that changed and are now `whole`:
- a private constructor built inside its module (p/private_inside.lus);
- a binder held at `ghost` is no candidate (LUS4018, as the text says);
- an unknown fixed by the one token that answers at the end of the
  statement (p/order.lus `waits`);
- `Owes`/`Gives` named by a tuple pattern on an operator.

## Defects

Programs the compiler accepts and the text refuses, with no declaration
missing from the library:

- m2/main_wrong.lus is accepted: `main` of a wrong type (LUS6005), and a call of `main` (LUS2041).
- m2/main_none.lus is accepted: a root module with no `main` (LUS6005).
- m2/atomic_invariant.lus is accepted (library root): a read and a call that runs while an `.Atomic` `Opened` is held (LUS4024).

Accepted programs whose refusal also waits on a library declaration:
- m2/invariant_level.lus: an invariant whose content holds a type (LUS2006); needs the `lowest` mark.
- m2/masks.lus: a `Mask` stored in a `type` (LUS4025); needs `#[property(of_thread)]`.

An error the compiler gives of itself, met in my part but belonging to a
path rule of memory.md:
- `answer.pointer.dereference` of a constant is LUS9003, "does not read a step after the address of a constant yet" (p/frozen.lus:30).

No crash and no LUS7001 met.

## What the text does not settle

- tokens.md, What a request takes, says a fixed part "leaves `p - q`". A
  `Part` has no `-`: the compiler says "a part has `+`, `*`, `/` and the
  orders", and memory.md, Parts, lists no difference. The rule needs
  either a difference of parts or "leaves the `r` with `p == q + r`".
- tokens.md, Coherence, gives its error no code.
- concurrency.md, Orders, links Decided equality for the failed hole. The
  compiler reports such a hole, a proposition that computes to `Empty`,
  as LUS3001.
