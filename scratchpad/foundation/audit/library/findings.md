# The library as the root: why each file does not check

Every file of `library/` and `examples/` was checked with the library as the
root, and each error was weighed against `language/`. A defect of the
library was fixed in the library. A defect of the compiler has a program
in `programs/`, and the unit of `../plan/plan.md` that closes it is named
below, or "none". A program is accepted by the text. Its header says what
the checker gives today. Run one from the root of the repository:

    compiler/target/debug/luminus check --root std=library scratchpad/foundation/audit/library/programs/FILE

The line numbers are those of the files at 889f984, before the entries
were put in order (7e0868d), which moved some lines of `arc.lus` by a few.

## Fixed in the library

- `logical.lus` (7a4ea75):
  - 187, 203, 205, 236: `cast(Family = law.Invariant)` gave a function to
    `ghost Type` where a function to `Type` is asked; a mark is part of a
    type (theory.md, Conversion and equality). It is a lambda now.
  - 138: `copy` did not write `a` and `b` of `cut`, as `cut` asks.
  - 236: `start` read an equation in the direction it is not stated:
    `symmetry(alone)`.
- `bytes.lus` 2729 (c0d16bd): a literal where nothing runs is a `Natural`,
  so `length_of_replicate_is_count(0)` spoke of a list of `Natural`. It
  takes `T = u8`. The checker said LUS9002 where a mismatch was meant.
- `arc.lus` (859fe31): `new` dropped the Heap by taking `.made` of
  `allocate`'s result; `get` read `held.value`, a parameter of `Arc` and no
  field.
- `mutex.lus` (889f984): the `outcome` of `compare_exchange` has as type a
  `match` on `ok`, which the search reads no former of: it is named.

No other file had a defect of its own.

## Entries in the order of the declaration, named where the callee runs

Committed ahead of unit 8: 7e0868d (library) and 1c6dd2a (examples). Each
entry fills the binder it filled before. The diagnostics of every file are
the same set of (file, code) as before, read by hand for rounding.lus,
system.lus past line 21, and error.lus.

- **Named:** 10 entries, all patterns of `alloca`'s result in system.lus:
  `(cell, empty)` became `(at = cell, access = empty)`.
- **Reordered:** 179 lists, 192 entries moved (library 166, examples 13).
  Most move a named entry written last to its place:
  `arc.new(value = 7, T = u64)` became `arc.new(T = u64, value = 7)`.
  - calls: 140 lists, 160 entries;
  - constructors: 21 lists, 21 entries;
  - type formers: 8 lists, 9 entries;
  - patterns: 8 lists, 8 entries;
  - tuples: 2 lists, 2 entries.
- **A bare name of another binder** (the case with no fix): none.
- **Size of the library, for unit 8:** lists at counted callees against
  erased ones:
  - calls: 850 / 21,540;
  - constructors: 361 / 1,883;
  - patterns: 493 / 1,293;
  - tuples: 221 / 140;
  - type formers: 1,438, all erased.

  Of the entries by place at counted callees, 543 are bare names of their
  own binder, which the rule accepts.
- **How the classes were found:** the class of each callee was rebuilt from
  its declaration, since the compiler reports none. Each class was then
  probed against the compiler: the probe calls the callee with its binders'
  names reversed. All 591 callees the probe could tell (535 erased, 56
  counted) agreed. 112 callees with binders of one type, and 223 with fewer
  than two written binders, could not be probed this way.
- Lambda parameter lists were left alone: the rule names calls,
  constructors, tuples and patterns.

## Compiler defects, by cause

### A token request whose head is no rigid former is not searched (LUS9003 "does not search for the token yet")

- **Unit:** 16.
- **Lines:** chain 109; mutex 152, 241, 445, 491; arc 654; array_list 91 (and behind 686); linked_list 340 and the `Entry` builds; examples/flag 112, 140; mutex.unlock (from mutex_counter).
- The head may be a type variable (`inner: P`), a field of a key record (`A.Owned(...)`, `A.State(instance)`), or a variable fixed to a tuple type. tokens.md says only "has its type former": it should say that the head is what the type reduces to, a variable or a projection included. The library's `Allocator` depends on it. Compiler: `tokens.rs` `read` takes only `Shape::Rigid`. No row of unit 16 has it.
- **Programs:** `programs/token_head_not_former.lus`, `programs/token_of_a_key_former.lus`, `programs/token_typed_by_binder.lus`.

### Open arguments of a request are not unified when they depend on each other or sit inside an argument

- **Unit:** 16.
- **Lines:** logical 254; chain 180; arc 413, 435, 452, 704, 749, 794, 865, 939, 1075, 1238; mutex 302, 370, 527; examples/mutex_counter 60.
- tokens.md: the arguments a request leaves open are found by unification. The text does not say what happens to an argument that is only partly open, such as `.Prepend(item, rest)`. The library assumes it is unified. Today the checker gives LUS9003 "term its own rules refuse", LUS2002 or LUS4018, depending on the shape. Row a5.4 (facts_open) covers facts only.
- **Programs:** `programs/token_open_type.lus`, `programs/open_request.lus`, `programs/open_request_update.lus`, `programs/token_open_inside_argument.lus`.

### One candidate answers, and the search mends two

- **Unit:** 16.
- **Lines:** memory 1495 (`join_part`, declared later in the file: LUS1004).
- tokens.md: exactly one candidate answers, so it is taken. The checker joins `left` and `right` instead, then splits.
- **Programs:** `programs/one_answers_no_mend.lus`.

### A content is not compared by decided equality

- **Unit:** 16.
- **Lines:** array_list 686; linked_list 340.
- Row a5.7, `a5/m2/content_equal.lus`: no new program.

### A tracked function holds its binders as if they run

- **Unit:** 5.
- **Lines:** memory 1483, 1495, 1499; mutex 398; linked_list 238 (behind).
- theory.md, Three kinds: a tracked function holds its binders as the fields of a value held `tracked`, a `free` one at `ghost`, a `linear` one `tracked`. The checker gives LUS4001 when one is passed to a tracked callee, to `self`, or to its own result. Row a7.2 covers only the `free` fields of the result.
- **Programs:** `programs/tracked_argument.lus`, `programs/tracked_binder_linear.lus`.

### The fields of a match on a `tracked List(E)` are read as `ghost`

- **Unit:** 3.
- **Lines:** linked_list 238, 253, 372.
- Row a1.36 (`a1/p2/tracked_ghost_list.lus`) covers it.
- **Programs:** `programs/tracked_list_fields.lus`.

### A proposition typed by an indexed ghost `type` not marked `proposition` is not searched

- **Unit:** 8.
- **Lines:** linked_list 266, 282, 301 (LUS2053), 422, 498, 562, 643.
- Row a1.24 (`a1/p2/prop_unmarked.lus`). `Chained` is such a type.

### A `Type` argument stuck only at a key of the definition is LUS2029 at the definition

- **Unit:** 10.
- **Lines:** bytes 1851, 1855 (so device.lus and every importer of bytes).
- values.md, Keys: it is computed in each copy.
- **Programs:** `programs/key_stuck_at_own_key.lus`.

### At an erased call a key's argument is computed

- **Unit:** none.
- **Lines:** examples/seq_cell 49 (`at_elimination`).
- values.md: at a call that is not compiled, a key's argument is an erased argument. The checker computes `P: tracked Type` of a tracked function.
- **Programs:** `programs/type_argument_of_erased_call.lus`.

### A cast of a token typed through a definition, in a tracked function, is LUS4002

- **Unit:** 27.
- **Lines:** logical 271.
- proofs.md, Equal types. The cast is accepted when the token's type is written with the former itself. a6.24 is the sibling for code that runs.
- **Programs:** `programs/tracked_cast.lus`.

### A constructor value is not cast along a hypothesis

- **Unit:** 27.
- **Lines:** linked_list 456.
- proofs.md, Equal types holds for any value. The checker casts a variable, but unifies a constructor's result with the expected type.
- **Programs:** `programs/cast_of_a_constructor.lus`.

### Equalities are not shared between the closure and the arithmetic

- **Unit:** 28.
- **Lines:** bytes 1912; arc 93, 398, 1213.
- An equation of two words is not read as one of their numbers (theory.md: a view is injective). `Part` sums inside a constructor are not decided. Congruence does not reach the arithmetic.
- **Programs:** `programs/word_equation_as_numbers.lus`, `programs/part_sum_in_constructor.lus`, `programs/equality_shared_through_call.lus`.

### An unknown applied to a bound variable (a1.29), and inversion

- **Unit:** 28.
- **Lines:** threads 103 (`R` of spawn; `R = R` passes); examples/arc_shared (`R` of threads.start); binary_search 103, halves 38/65, slots 378 (a `List(T)` content of an array, a4/m2/arrays.lus:12).
- Rows a1.29, a4.38: no new program.

### A match on a call does not refine the expected type

- **Unit:** none (nearest 18).
- **Lines:** atomic 180, 191.
- syntax.md, Refinement: a scrutinee that is no name is a binding, read as such in the expected type.
- **Programs:** `programs/refine_call_scrutinee.lus`.

### Deciders: a hole's certificate, and Objective under a refinement

- **Unit:** 18.
- **Lines:** arc 208 (LUS9003, certificate does not refute), arc 519 (LUS2008).
- No row names either. Unit 18 is the nearest.
- **Programs:** `programs/decided_hole_hypothesis_of_branch.lus`, `programs/objective_under_refinement.lus`.

### `NoMask` decided by the walk

- **Unit:** 20.
- **Lines:** memory 1503 (a5.26); so `memory.malloc` does not check, and examples/heap 15, lend 21 fail (LUS2008).
- Already in the plan.

### `Full` by the type: a type with no array is full

- **Unit:** 32.
- **Lines:** chain 139; arc 723; linked_list 506, 652 (behind); examples/binary_search, halves (behind).
- Row a6.11/a6.12.
- **Programs:** `programs/full_without_array.lus`, `programs/full_by_the_type.lus`.

### A `Filled` hole of a slice of a local array: the checker accepts and the kernel refuses (LUS7001)

- **Unit:** 32.
- **Lines:** examples/lanes 113.
- A fault: the kernel refuses what the checker wrote. It also warns LUS2053 on the binder.
- **Programs:** `programs/filled_slice_kernel.lus`.

### Arrays cut by cell and by range, and mended

- **Unit:** 33, 34.
- **Lines:** memory 1694, 1833, 1876 (LUS4008).
- The range moves of memory.lus. Already in the plan.

### Two allocations are apart

- **Unit:** 35.
- **Lines:** examples/files 37, widths 92, lanes 278, error 83.
- memory.md, Addresses: a frame local and a constant of read-only data are two allocations.
- **Programs:** `programs/allocations_apart.lus`.

### Some-types named by their parameters

- **Unit:** 36.
- **Lines:** array_list 104, 150, 260, 393, 421, 453, 554, 588, 633, 665, 716, 757.
- syntax.md, Some value of a type. Rows a1.27, a1.28 and a4.5 fail the same way.
- **Programs:** `programs/some_type_by_name.lus`.

### A `match` in a tracked lambda on a token `Out(old)` is LUS2029

- **Unit:** 40.
- **Lines:** arc 1178.
- It passes outside the lambda. No row names it.
- **Programs:** `programs/tracked_lambda_match_on_indexed.lus`.

### A lambda's pattern waits for a binder that a later token fixes

- **Unit:** 16, 40.
- **Lines:** arc 749 (LUS2002); examples/flag 68 (`Kept`).
- syntax.md does not say whether a lambda entry waits for a binder that a token later in the statement fixes.
- **Programs:** `programs/lambda_binder_from_token.lus`.

### The `_` of `Effects(append(_, done))` is found at an exit

- **Unit:** 42.
- **Lines:** threads 104, 118; examples/same_cell 17.
- library.md, The trace.

### `rep(pack(x))` at an open `T`

- **Unit:** 48.
- **Lines:** bytes 2760.
- memory.md, Layout: "where layout computes". The text should say that `layout(Unaligned(T))` computes at an open `T`.
- **Programs:** `programs/rep_of_pack.lus`.

### `std.target` is written by the compiler

- **Unit:** 50.
- **Lines:** system 21; about 50 errors stand behind it and were not analysed.
- Row a5.37.

### A default on a value parameter of a former whose class runs is LUS2022

- **Unit:** 51.
- **Lines:** array_list 67; linked_list 410; chain 68.
- syntax.md, Defaults, uses ArrayList's `A: Allocator = memory.malloc` as its own example. owed.md, block 8: "a default the result of a constructor leaves out". It is unit 51's, and worth a row in an earlier unit, since three library types need it.
- **Programs:** `programs/type_parameter_default.lus`, `programs/default_on_parameter_of_former.lus`.

### Reading a number reads a shared term once per occurrence: `power_of_two(K)` costs 2^K

- **Unit:** 23.
- **Lines:** rounding.lus never ends: `normal_ratio_has_normal_logarithm`, rounding:2027, reads `power_of_two(bias(.Double) - 1)`. examples/error.lus imports it..
- Compiler: `reading.rs` `read_number`. proofs.md does not say that a value read twice is read once. It should, or reading through a definition is exponential.
- **Programs:** `programs/power_of_two_read_once.lus`.

### A view's atom first met as `pattern(x)` states no range

- **Unit:** 29.
- **Lines:** examples/bits 60.
- **Programs:** `programs/view_range_first_spelling.lus`.

### `{ a + b }` of words is read at `u64`, not as a grouping in `Natural`

- **Unit:** none (nearest 30).
- **Lines:** examples/bits 72, 83.
- values.md, Propositions over numbers.
- **Programs:** `programs/grouped_leaves.lus`.

### `natural(s)` of a constant operation's result is an atom

- **Unit:** none.
- **Lines:** examples/bits 156.
- **Programs:** `programs/constant_operation_number.lus`.

### `to_integer` of a float an external gave does not reduce

- **Unit:** none.
- **Lines:** examples/floating 148.
- **Programs:** `programs/float_result_is_literal.lus`.

### A read of an element is its content

- **Unit:** 14.
- **Lines:** examples/exposed 31, table 74.
- Row a4.3.
- **Programs:** `programs/read_element_is_content.lus`.

### Conversion of a chain against the expected type of a lambda

- **Unit:** not minimized.
- **Lines:** logical 2147 (`singletons_at_one_key_join_entries`).
- It passes when `a` and `b` of `maps_with_same_entries_are_equal` are written and each step of the chain is ascribed. Each step and each conversion checks alone.

### LUS4021 at a tracked call whose proposition hole is decided

- **Unit:** not minimized.
- **Lines:** memory 1927, 1951 (`held_ranges_do_not_overlap` -> `meet_apart`).
- Giving `meet` by hand removes it. Small programs of the same shape pass.

### LUS2053 warns on a binder a hole decides

- **Unit:** text.
- **Lines:** memory 863, 895; device 45; invariant 181; bytes 1826, 1959, 1972; prophecy 53, 54.
- syntax.md lists what LUS2053 excludes, and omits the goals that Decided holes and the declared judgments answer (`Full`, `Filled`, `NoMask`, `Plain`, `Valid`, `Kept`, `Pads`). The text and `warn_defaults` should exclude them.

## Where each example stops

hello.lus has no error of its own; it fails on the library files it imports.

- arc_shared 59: main's Mask (45). Behind it: `.made`/`.result` projections (15), `R` of threads.start (28), `handle.pointer` (13), `NoMask(u64)` (20), main's `Blocking` (text, below).
- binary_search 103, halves 38/65, slots 378: a `List(T)` content of an array (28), then `Full(contents(items))` (32).
- bits 37 (13), 60 (29), 72/83 (grouping), 156 (constant operation).
- counter 20, 29, 33: static memory (46), main's tokens (45).
- error.lus: never ends, because of rounding.lus (23). With that body stubbed it ends in 26 s; then 83 is two allocations apart (35).
- exposed 31, table 74: a read of an element (14).
- files 37, widths 92, lanes 278: allocations apart (35).
- flag 68 (40), 112/140 (16), 152 (45).
- floating 148: float result (none).
- heap 15, lend 21: `memory.malloc` does not check, memory 1503 (20).
- lanes 87/94/102 vectors (49), 113 (32, kernel fault), 128 `content_at` of an `append` (31, a6.10), 252 `Aligned` (29, a4.46).
- mutex_counter 60 (16), 77 (45).
- register 25: main's `Device` (45), then `.got` (15).
- same_cell 17: the `Effects` log where branches meet (42).
- seq_cell 75 (45). 66 is left open: `natural(loaded) == 10` fails right after the load, though each step holds alone.
- slots 286, 357 are left open: both casts check once `from` is written. No small program found, no unit.
- table 33 (41, a2.13), 43 (43), 48/60 (14).
- tagged 39: the facts of the access are no hypotheses (35, a5.18), then `Aligned` (29).
- words 28: the moves over bytes (47).

## What the text leaves open

- tokens.md, The search: "has its type former". Whether the head may be a
  variable, a projection of a key, or a stuck `match` (unit 16, first cause).
- tokens.md: an argument of a request that is only partly open.
- syntax.md: whether a lambda's entry waits for a binder that a later token
  of the statement fixes.
- memory.md, Layout: "where layout computes" at an open `T` (`rep(pack(x))`).
- proofs.md, Terms: that a value read twice is read once.
- syntax.md, LUS2053: the goals a hole decides are not excluded.
- library.md, main: lists no `Blocking`, which effects.lus, threads.lus and
  four examples expect main to hold (unit 44 replaces it).
- A projection of a call that is a term with a tracked field, `give().made`:
  nothing says whether the other tracked fields come back into scope.

## What the plan has to change

- Unit 16 gains three rows: a request whose head is no rigid former, open
  arguments that depend on each other or sit inside an argument, and one
  candidate that answers taking precedence over a mend.
- Unit 5 gains a row: the binders of a tracked function, not only its
  result, are held as the fields of a value held `tracked`.
- Unit 27 gains two rows: a cast of a token typed through a definition, and
  a cast of a constructor value.
- Unit 28 gains the three programs of shared equalities.
- Unit 23 gains the cost row: a shared term is read once. Until then
  `rounding.lus` and what imports it cannot be checked within a minute, so
  unit 51 needs it.
- The default on a value parameter of a former that runs (unit 51 today)
  is needed by `ArrayList`, the linked list and the chain; it fits an
  earlier unit.
- Five causes have no unit: the refinement of a call scrutinee, a key's
  argument at an erased call, `{ a + b }` of words, a constant operation's
  number, a float result's bits.
- Unit 22: 37 of the 138 diagnostics of the first run were LUS2001 or
  LUS2002 with no detail, and every LUS4018 said only "none of its type is
  here". With one error per definition, each cause took a series of probes
  that change one thing at a time.
