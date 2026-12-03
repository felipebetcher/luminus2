# What remains between the compiler and `language/`

Checked at `8053e4ee6`; group 1 was closed at `59f8ec609`, where the net
and the programs that fail were run again, and groups 3 and 4 on
`build/function-values`, where the net was run again, and group 6's
three programs on `build/traces`, where the nets were run again. The programs that fail, each with its cause, are
in `failing.md`, by group. This file says the order to build the groups,
what remains that no failing program shows, the decisions open, the
waits of the meetings and the two lists of `coverage.rs`.

What was run: the net over the programs that fail
(`net=programs`), `luminus check` on each, the test `coverage`, and
`luminus check` on the probes of `scratchpad/health/probes/` that the rows
below name. The test of meetings was not run; its count is the one the
round was given.

## The counts

| What | Count |
|---|---|
| Programs of the net | 764, 16 fail since groups 6, 7, 8, 12, 13, 14 and 15 closed; `loops/address_and_part.lus` marks the search group 5 reads no path for |
| Groups of `failing.md` | 3 of one cause each (2, 5, 6), and one of single errors of the library and the examples |
| Programs that are faults (LUS9003) | 1 of the 13 still faults (`library/array_list.lus`); 12 no longer fault, 9 of them pass |
| Kept out (`KEPT_OUT`) | 7 |
| Waits of the meetings (`tests/meetings/waits.txt`) | 29 |
| 26 | `==` in tracked code at a type with a `DecidableEquality` and no `Order`: LUS2001? | no: accepted. The operation is erased in tracked code, so the decision the table gives is computed in an erased position | values.md, Where an operator stands, "Erased, it is the call of the instance's operation in an erased position"; tokens.md, Operators, "computed where the operation is erased" | `operators/erased_in_tracked_code.lus`, `compared` | no: LUS4001 (`failing.md`, group 22) |
| 27 | Arithmetic at a machine word in tracked code | a defect: accepted, as 26, by the same sentence | the same | `operators/erased_in_tracked_code.lus`, `summed` | no: LUS4001 (group 22) |
| 28 | A top-level value whose type is found from itself, holding a lambda with an operator | a defect: whether the lambda is code is read from the type of what is computed, written or found, and waits for it | values.md, What runs, "Where a definition writes no type" | `operators/beside_a_constant_of_no_type.lus` | no: LUS2016 (`failing.md`, group 23) |
| 1 | A token used by one branch and not another: LUS4001 or LUS4023? | LUS4023: a token is the exception to the count's "used by one branch and not another"; the meeting compares what the paths leave. A `linear` value is LUS4001 | theory.md, Classes, Counting, "A token is the exception of the last" | `usage/used_by_one_branch.lus` | yes |
| 2 | `Splits` of a `tracked` former: the instance and the arguments, or the instance alone? | the instance alone, whose premises hold at the arguments: it stands in the place of the walk, as for every judgment of such a former; Iris states `Fractional` per predicate as an instance | proofs.md, `Splits`, "whose premises hold at its arguments" | `judgments/splits.lus`, `wrapped`, `access` | yes |
| 3 | `Equal` of two function types of one kind that differ in a mark | `Empty`, as two kinds: they are two types mark for mark, and a cast between them would copy a `linear` binder | theory.md, Equality, the row of two function types of one kind | `equality/marks.lus`, `apart_functions` | yes |
| 4 | The counterexample at the integer sort | an integer for each atom, negative where the goal needs it: "a natural number" was a slip | proofs.md, Decided arithmetic, Outcomes, "an integer for each of the integer sort" | `arithmetic/integers.lus`, `below` (`values="x = -1"`) | yes |
| 5 | A disjunction goal: is a constructor of no field a case, may a field be any proposition? | yes and yes: each field is a proposition, and a case of no field needs no proof | proofs.md, Decided holes, Disjunction, "each of whose fields is a proposition" | `propositions/disjunction_of_any_case.lus` | any proposition yes; the case of no field no, LUS2002 (`failing.md`, group 24) |
| 6 | `cast` reflexivity "where `A` and `B` convert": before or after unknowns are solved? | after: the comparison solves no unknown, and the cast waits, as all that reads an unknown does and as Indexed types says of its indices; Agda and Lean postpone a problem blocked on a meta the same way | theory.md, Cast-Reflexivity, "The comparison solves no unknown" | `equality/casts.lus`, `on_reflexivity`; no source form gives a cast an unknown the comparison would solve, so no program refuses the other reading | yes |
| 8 | Variance: do "the global of a `type` statement" and "a lemma is compared by its body" give verdicts? | no: each says how the rules above apply, the first to a `type`'s parameters, which the bullet of irrelevant levels already names, the second to a lemma, whose levels are read as any definition's. Both now say so | theory.md, Variance, "The parameters of a `type` are its former's binders"; "A lemma's levels are read by these as any definition's" | none: a sentence that gives no verdict has no program | yes, no code reads them |
| 9 | Is positivity a property of the one walk of a type? | no: it reads the same parts by the same polarities, but as written, a definition at a time, which the walk at the weak head cannot | theory.md, What a type is made of, "Positivity is no property" | the programs of `inductive/` that refuse by positivity, unchanged | yes (`positive.rs`) |
| 11 | A record that holds what may not end "may be a key", against the bullet after it? | the bullet: a key's argument is computed as a `constant` is, where such a record stands only under a former or a projection of a field that ends | syntax.md, Termination, In a record, "The argument of a key is computed as a `constant` is" | `termination/bound_then_given.lus`, `record_to_a_key` | yes, LUS5003 |
| 12 | Is `natural(1)` (values.md, Integers) a program? | no: an example written short. The text writes `natural(width = .Bits8, 1)`, and says nothing fixes the width in `natural(1)` | values.md, Literals, Integers, "`natural(width = .Bits8, 1)`" | `literals/numbers.lus`, `one`, `no_width` (LUS2002) | yes |
| 13 | A field mentions "after evaluation with definitions folded", or as written? | as written: the cells follow from the declaration alone, and a mention that computes away costs only a check at the mend | memory.md, The cells of the fields, "as the declaration writes it" | none: the two readings differ only on a field type written with a redex, which no program writes; `memory/some_type_cells.lus` and `memory/index_through_a_dependent_field.lus` show mentions as written | yes (`luminus_typing`, `cells.rs`) |
| 14 | Is a cell of no size apart from every allocation? | yes: apart is what the search reads, no cell of one in the other, which a cell of no size holds; its number may still be another's, which `==` on addresses reads, and only two cells with a size are at two addresses | memory.md, Addresses, "Apart is what The search for tokens reads" | `memory/allocations_apart.lus`, `beside_empty`; `memory/a_cell_of_no_size.lus` | yes (`addresses.rs`) |
| 16 | A server loop where nothing runs: accepted, or checked that only a function that runs makes an `Observable` event? | accepted as anywhere: each external that makes such an event is an action, which rule 6 keeps out of code where nothing runs, so such a loop has no turn with one. That the library declares them so is an assumption of the library, as the type of each `external` is, and needs no check of its own | library.md, The trace, "each external that puts one on the trace is an action" | `loops/server.lus`, `tracked_serve` (LUS4021 at the event) | yes |
| 17 | Are the names library.md lists as roles (`Below`, `make_signal`, ...) roles with `#[role]`? | no: a role is a definition a form of the language reads, as rustc's lang items; the fifteen no form reads are named apart as read by their type alone | library.md, Roles, "A definition the chapters name that no form reads" | `modules/no_such_role` (LUS1015 at `#[role(Below)]`) | yes |
| 18 | Capture by the result, "decided under its binders": with the facts of the environment? | with them, as any judgment is decided: a fact `Objective(T)` is a proposition, which holds at every view | syntax.md, Functions, Capture by the result, "with the facts in scope there" | `judgments/capture.lus`, `by_a_fact` (and LUS4028 without the fact, probed) | yes |
| 19 | Where `layout` is stuck: the text's list, or a size of `2^64` bytes too? | that size too, as compilation.md, Layout, already says: no word holds the size | memory.md, Layout, "and a type of `2^64` bytes or more" | `memory/no_layout.lus`, `huge` | yes |
| 21 | Is a bell a form of the library, or an example of a wait? | an example: any form a program builds to wait for another agent is a wait; the library has none | concurrency.md, Waits, A wait, "as a bell one thread rings" | none: no form to write | yes |
| `rules_have_programs` | 5 rules |
| `sections_have_refusals` | 7 pairs |
| Decisions open | 20, listed at `fbd24043f`; A and B are built |

## The groups in order

First what another group or a program of two groups waits on, then the
programs opened for the effort. "Opens" is the programs that pass with
that group alone; "with" names the programs that pass once two are done.

| # | Group | Opens | With | Effort |
|---|---|---|---|---|
| 2 | Captures | 1 | | the evidence of the facts of a capture, part of the term (below) |
| 5 | What reads a failed definition's value | 0 | `table.lus` (and its fault) | not built now, by the owner's decision (`failing.md`) |
| 6 | A log whose join takes apart what was added, at a loop's exit | 1 | | a question of values: what a stuck `match` takes apart |
| 16 | The library's single errors | 7 alone, `logical.lus` with 2 | `arc`, `array_list`, `linked_list` with the faults | each to read |

Groups 9, 10 and 11 are closed on `build/memory-forms`, and so is the
view `arc_shared.lus` 40 needed; groups 8, 12 and 13 on
`build/decided-holes`. What `arc_shared.lus`, `array_list.lus` and
`table.lus` say after them, and what each still needs, is in
`failing.md`.

So 22 of the 44 counted at `59f8ec609` pass with groups 2, 5 to 15 and
decision B, beside the 2 groups 3 and 4 and the 3 of group 5 opened; 8 more with group 16
(`logical.lus` with group 2); the 13 with faults need the other session
too, and 4 of them a group here as well (`table`, `arc`, `array_list`,
`linked_list`); `operator_before_its_instance` waits on its fault alone,
and `padding_read.lus` says one error of a cause of its own besides its
fault.

### The first three, to start

**2. Captures.** The congruence of a call, the shortcut `types` that
dropped a capture in an erased position, and what the checker solved
inside a lambda are closed on `build/captures`. One cause is open.

The facts held in fields (`judgments/objective_in_a_field.lus`), not
now. proofs.md, `Objective`: "an erased field of a record in scope is
one". Decided: the checker gives the evidence and the rules check it by
lookups, and the evidence is part of the term, not of the log, since a
block read from bytes must hold what its check needs, as GHC writes the
evidence its solver found as bindings in Core, which Core Lint checks,
and Lean and Agda elaborate an instance argument into a written term.
What was found:

- No obligation of the count goes to the checker: each is judged by the
  count from the class of a type (`luminus_count/src/log.rs`, `judge`).
- The facts at a capture include the lambda's own binders and what its
  body bound before the mention, so the evidence cannot stand in front
  of the lambda.
- Kept in the log it would be a second channel beside the obligations,
  waiting where the captured type waits, and a block read from bytes
  would hold nothing of it.

Before a form is added to the term language, the session that builds it
checks whether a form that exists carries it: a statement the checker
writes at the head of the lambda's body, where its binders are in scope,
binding the proof of `Capturable(P)` by its path, which the rule of
capture finds among the lambda's own statements and nowhere else; or a
premise the checker fills, as a key premise the table fills is written
where the statement stands.

**5. What a run reports.** Built on `build/what-a-run-reports` but what
reads a failed definition's value (`failing.md`, group 5), which the
owner decided is not built now: no failing program rests on it alone,
and its write-up stays as the starting point.

**6. A log whose join takes apart what was added.** Program:
`loops/log_of_its_own_in_a_loop.lus`. Its three programs before,
traces taken off a log, pass on `build/traces`. File:
`luminus_checker_asking/src/log_entries.rs`, `layer`. Text: syntax.md,
Where paths meet, Logs; When a definition unfolds. At a loop's exit the
index is `join(t, o)` opened at the variable `o` to a `match`, which the
taking off does not read as a join (`failing.md`). Must not: name a
monoid or a former; read a join by a shape the monoid's own `join`
does not give.

## What remains that no failing program shows

**One walk of a definition that calls itself.** A definition of a cycle is
walked once with no fuel, and walked again from its source with a fuel
binder where its lists do not go down (`luminus_checker`, `measure.rs`,
`again_part`): whether the cycle needs a fuel is known only once its bodies
are walked, and the first walk keeps no binder for it. One walk would give
each definition of a block that calls itself the fuel binder from the start,
as a loop and a local function have, its calls passing it on unchanged where
a list goes down. That changes the type of every recursive definition, the
library's too: a change of design, not now.

**The steps of the walk as rules written as values.** Each kind of
`Step` (`steps.rs`, twelve) is a hand copy of the arguments of the
function that was running, and each waits by a probe asked before its
rule begins. The named probes are second readers of their rules:
`sort_waits`, `verdict_waits` with `kind_waits`, `rows::split_waits`
with `fits_wait`, `code_waits` and `functions::open_binder`, five,
beside the `waits_on` of a head at each of 18 `postpone` sites. The rules
hold the structure that would remove them: a rule written as a value
(`luminus_typing`, `parts.rs`, `Parts`, `PartStep::Rests`) reads a part
before it takes it, writing nothing, and where its reading meets an
unknown it answers `Rests` with its state and its parts held, so its
driver keeps the wait as data and only the reading is done again.
Moving a step onto it is writing its rule as such a value and keeping
`Rests` on any unknown in the one driver (`luminus_checker_asking`,
`parts.rs`, `driven`, which keeps only a part of a loop's head now). No
failing program needs it. A closure run in an attempt and kept where it
waits does not serve: an attempt takes back the region, the log and the
unknowns, not the values a rule consumed, and `Typed`, which holds what
may not end, is not `Clone`, and a `Subject` is taken once
(`luminus_count`, `log.rs`); and a checkpoint is not O(1) by its code:
`Typing::checkpoint` costs the depth of the walk, the conversion layer
clones its stacks of comparisons and walks, and the machine marks the
depth of its own.

**A call of a loop that comes back, walked before an exit makes the
loop's type** (`language/values.md`, `loop`, In erased or tracked code).
The text says it waits for the type. `loops/exit_fixed_later.lus`
(`comes_back`) is accepted, and so are the same with a written variable
read after the call and in tracked code, run at `c7516d87e`. No program
was found that the reading of the loop's type at the call refuses
(`loops.rs`, `comes_back`, not read again).

The rows of the earlier reading, run again at this commit.

| Row | Case | Now |
|---|---|---|
| 1.1 | `.Some(value = 1).value` | built: LUS2025 |
| 1.2, 12.2 | `#[log]` before a forward declaration (`probes/syntax-definitions-attributes.lus`) | stands: LUS9004, then LUS1007 resting on it |
| 1.3, 1.4, 1.5 | a step after `Self(...)`, `!=` deciding two numbers, `no_statement_takes` | no program reaches them; not tried again |
| 4.1 | a top-level instance whose type the checker finds (`probes/tokens-traits-and-instances-fault.lus`) | built: accepted, since the replay reads a constant standing entered as a subject (`compiled.rs`) |
| 5.1 | a call that is no term read by a hole with the branch's hypothesis (`probes/syntax-match-refinement-a-call-that-is-no-term.lus`, `by_call`) | stands, and changed: LUS9002, the budget `stack` passed at 16, where it was LUS3001 |
| 5.2 | a run with no `Equal` role (`probes/no-roles/main.lus`) | stands: LUS1004 |
| 10.1 | the outcome at the rational sort (`probes/proofs-decided-arithmetic-outcomes.lus`) | stands: LUS3008 with tops and bottoms of 0; with no program, `two_parts` over `Part` is LUS3001 with `part_top(a) = 0` |
| 10.2 | nine factors (`probes/proofs-decided-arithmetic-the-facts-of-products.lus`) | stands: LUS3008 (`DIVIDED = 8`) |
| 11.1 | a device declared in a module the root reaches (`probes/library-main-devices-of-a-module/`) | stands: LUS4018 at `poke()`; run with `luminus check`, not as a build |
| 12.3 | two errors on one term (`probes/values-constants-and-keys-functions-the-checker-runs.lus`) | stands: LUS2029 and LUS2030 |
| 12.4, 12.6 | `Valid` with no counterexample, no byte named | stand: "not read as a value", "the length is not shown" |
| 12.5 | `Plain`: an instance's premise (`probes/proofs-valid-plain.lus`) | stands: LUS3001 at `sized` |
| 12.8 | the counterexample of a key by cases | stands: `natural(x) = 1`, `power_of_two(bits(w)) = 2` |
| 13 | the backend: `compilation.md` | stands: no program runs |

Rows 2.1, 2.2 are group 2; 6.1 the faults' session;
7.1 group 12, closed; 8.1 group 11, closed; 9.1, 9.2 the old group 6,
not run again since it closed; 12.1 group 5; 12.7 group 13, closed.
Row 9 does not wait on decision 16: its loops run code.

Not checked again here: the workarounds of `mutex.lus`, the roles the
library lacks (decision 17), a public read of `system.lus` that writes its
events, and the lemmas of `model/` for the externals added.

The 207 rules not read case by case, in five batches (names and entries;
paths and loops; cells and tokens; values and constants; what a run
reports and the backend), are as listed at `fbd24043f`: none was read
since.

## Decisions open

Each is answered by one line. The current answer of the compiler is said.

Decision B is made and built: a declaration ahead that a table reads,
an instance or a role, opens a stretch to its definition, one block with
it, and a statement of the stretch shares the block's levels (tokens.md,
A stretch; theory.md, Blocks).

### Made

Each with the sentence that now says it, the program that states it, and
whether the compiler agrees.

| # | Question | Made | The text | Program | Compiler |
|---|---|---|---|---|---|
| 25 | Is the second mend taken where the first does not answer? | yes: which mend is read, never tried; the second where a field holds a token the shell does not name | memory.md, The mend, "Which mend is taken is read, not tried" | `memory/mend_after_a_write_through_a_field.lus` | no: LUS4018 (`failing.md`, group 18) |
| 20 | Which section a diagnostic names, where two sections write a code | the rule that asked the check; a section that says what another's rule makes of its form links to it and writes no code. 22 of the 29 pairs, and the thirtieth (tokens.md LUS4005), were such sections: each now links, and its section is out of the code's row (`code.rs`). 7 are rules of their own | errors.md, top, "A section writes a code only where its own rule asks the check" | the 7 programs of `failing.md`, group 19; `tokens/answered_where_the_statement_ends.lus` | the 23 yes; the 7 no (group 19) |
| 22, 7 | Which code, where a failing goal belongs to two procedures | LUS3001, the counterexample of decided arithmetic | proofs.md, Decided equality, Two procedures, "A goal both read"; Decided holes, Failure | `equality/decided_errors.lus` 33, `propositions/proof_at_the_top_level.lus` 7 | yes |
| 23 | A `Type` argument that mentions a variable of the caller | accepted: a variable of the program is erased inside a type; the instance is computed up to it, and has no layout where its layout reads one | values.md, Keys, "The argument of a `Type` binder" | `constants/type_argument_mentions_a_variable.lus` | no: LUS2029 (`failing.md`, group 20) |
| 24 | A lemma whose type is written through a name | it is a lemma and states no rule: a rule is read off the type as written, since `Computes` and `Gives` are definitions that compute to what they mark | theory.md, Rules of computation, "The type is read as the lemma's statement writes it"; Rules of a goal | `computation/rule_through_a_name.lus` | yes |
| 29 | A rule of a goal with no binders | a rule: a function of no binders is a function, and its rule is its lemma called with no argument | theory.md, Rules of computation and Rules of a goal, "A function of no binders" | `computation/rule_of_no_binders.lus` | no: LUS2001, the writer reads no values as no call (`failing.md`, group 21) |

### Open

The twenty listed at `fbd24043f`, of which none was settled since: the
text changed in four commits (`4309497cf`, `8ea3ae1be`, `18fe70873`,
`561817852`), on the scrutinee of a `match`, the result of a constructor,
a role before a forward declaration and `Plain`, which touch none. Decision
15 was B, made and built above. Probes run again answer as recorded for 1 (LUS4023 and
LUS4001 by the case), 2, 3, 4 (`x = -1`), 10, 11 and 12; the others were
not probed again.

| # | Question | The compiler |
|---|---|---|
| 1 | A token used by one branch and not another: LUS4001 (theory.md, Classes) or LUS4023 (syntax.md, Where paths meet)? | LUS4023 for a token, LUS4001 for a `linear` value |
| 2 | `Splits` of a `tracked` former: an instance and the arguments the walk enters, or the instance alone? | the instance alone |
| 3 | `Equal` of two function types of one kind that differ in a mark: the equality of their parts, or `Empty` ("mark for mark")? | `Empty` |
| 4 | The counterexample at the integer sort: "a natural number" for each atom, though an `Integer` may be negative? | `-1` |
| 5 | A disjunction goal: is a constructor of no field a case, and may a field be any proposition? | no; yes |
| 6 | `cast` reflexivity "where `A` and `B` convert": before or after unknowns are solved? | before: the cast waits |
| 7 | A failing `Equal` at a number type: LUS3001 or LUS3002? | LUS3001 |
| 8 | theory.md, Variance: do "the global of a `type` statement" and "a lemma is compared by its body" give verdicts? | no code reads them |
| 9 | Is positivity a property of the one walk of a type? | no: a walk of its own, as written |
| 10 | `Self` in an argument of a former of the cycle: followed through its body, or refused? | refused, LUS5004 |
| 11 | A record that holds what may not end "may be a key", against the bullet after it? | the bullet: LUS5003 |
| 12 | Is `natural(1)` (values.md, Integers) a program? | LUS2002 as written |
| 13 | A field mentions "after evaluation with definitions folded", or as written? | as written |
| 14 | Is a cell of no size apart from every allocation? | apart whatever its size |
| 16 | A server loop where nothing runs: accepted, or checked that only a function that runs makes an `Observable` event? | accepted, nothing checks it |
| 17 | Are the names library.md lists as roles (`Below`, `make_signal`, `set_signal`, ...) roles with `#[role]`? | the table has none; `#[role(Below)]` is LUS1015 |
| 18 | Capture by the result, "decided under its binders": with the facts of the environment? | with them |
| 19 | Where `layout` is stuck: the text's list, or a size of `2^64` bytes too? | that size too |
| 20 | Which section a diagnostic names: the one that states the code, or the rule the check was asked by? | the one that states the code (29 pairs below) |
| 21 | Is a bell a form of the library, or an example of a wait? | the library has none |

## The waits of the meetings

A line of `tests/meetings/waits.txt` is a failure known and owed: the code
reported, or no longer reported, in one statement of one program under
one rewrite or pair of rewrites, against the program as written, with the
phase that fixes it. A line that no longer fails is a failure. There are
29, and none waits on a group of `failing.md`: none of their programs
fails as written.

| Lines | Program, rewrite | What |
|---|---|---|
| 8 | `traits/instances.lus`, `shows_pair`, under four branch rewrites, LUS2034 and LUS4021 each | a key premise the table fills is written as a constant where the statement stands, not where its branch does |
| 2 | `tokens/an_address_fixed_later.lus`, `through-loop`, LUS4008 | inside a loop whose head waits, a decision that waits is read as not known; the step must be taken up where it woke |
| 8 | `tokens/an_address_fixed_later.lus`, `started`, pairs of branch rewrites, LUS4018 | a write that starts a cell, kept in a place in a branch with a copy beside, finds no access; not read |
| 8 | `elaboration/erased_writes.lus`, `index`, the same pairs, LUS9003 | a fault, of the same place as the line above |
| 1 | `constants/checker_function_local.lus`, `declared-ahead`, LUS2029 | a lifted local function closes its cycle late |
| 1 | `concurrency/region_resolution.lus`, `through-loop`, LUS2001 | the `id` `sequential_load` leaves out is the last `Name` in scope after an `open` in a loop |
| 1 | `matching/two_stopped_sequences.lus`, `reduce-binding-else`, LUS2001 | a message spells a stopped value by the term it stopped in; a binding with `else` and its `match` are two terms of it |

The 16 lines of `an_address_fixed_later` and `erased_writes` are one
matter, the places of the search under branches and loops
(`luminus_checker_tokens`, `waiting.rs`); the 8 of `instances.lus` one
other.

## The two lists of `coverage.rs`

`rules_have_programs`, 5 rules:

| Rule | What it is |
|---|---|
| `compilation.md#compilation`, `#values`, `#symbols`, `#atomics` | the backend: a program that runs |
| `theory.md#where-marks-are-written/three-kinds-of-function` | a program to fix: its one program, `elaboration/function_fields.lus`, marks it on the whole file, and `6550f1e16` added an error at line 59, so the file accepts no rule; the mark moves to an accepted statement |

`sections_have_refusals`, 7 pairs, each a rule of its own whose program
is refused with the code, the diagnostic naming another section
(decision 20; `failing.md`, group 19): syntax.md#definitions LUS2001;
syntax.md#inductive-types LUS2018; syntax.md#blocks LUS2001;
theory.md#where-marks-are-written LUS2001;
tokens.md#the-search-for-tokens LUS2002; values.md#loop LUS2001, LUS2012.

## Whether the fixes are at the root

Measured at `844cc36cd`. What was run: `luminus check` on the 31
programs that fail, and on 35 small programs written for this, one form
each. What was read: the 23 commits of `8053e4ee6..844cc36cd` that change
the compiler, `steps.rs`, the probes before each `postpone`, `blame.rs`,
`WAITS` of `structure.rs`, and the four references below. Counts of call
sites are scans, not readings.

**The answer.** The tail is mostly one by one: of the 56 errors that
still differ from the marks, the 27 read to a cause are 10 rules not
built, 11 single defects, 3 of pattern 2, 1 of pattern 1 and 2 decisions
open. Pattern 1 is the exception: the text has one rule for it
(syntax.md, Application: "What reads an unknown not fixed yet waits for
it") and the compiler has one probe for each form, so a form with no
probe faults. Small programs found 7 such forms in half an hour, and no
failing program shows them yet. Pattern 2 is not one root: its 11 fixes
sit in 10 different proposers.

### The fixes since `8053e4ee6`

Class: P1, a wait with no keeper (or a wait read as "no"); P2, a second
reader of what a rule reads; N, a rule of the text not built; D, a
defect of one function; O, other. Programs are those of the 47 that
pass because of the commit; errors are from the commit messages and
`failing.md`, "lib" for the library and the examples.

| Commit | Cause | Class | Programs | Errors |
|---|---|---|---|---|
| `59f8ec609` | an operator where nothing runs is the instance's operation; `Compare` becomes `Operate` | N (and P1 for one program) | 3 | 9, and 4 lib |
| `55831b053` | an operator beside a constant the checker runs | N | 0 | found by the meetings |
| `45ed64e2a` | a type whose own type waits (`Step::Type`) | P1 | 0 | new programs |
| `c2d34010b` | a call of a loop before its exit (`Step::Jump`) | P1 | 0 | 1 fault |
| `22663dda9` | the congruence the search writes captures what the rule of capture refuses | P2 | 2 | 1, and 31 lib |
| `6c4707962` | the decider of `Filled` reads an array its own way | P2 | 0 | 2 faults become LUS4005 |
| `bcf5d4b8f` | the search cuts and mends what the rules refuse | P2 | 3 | 4 |
| `e555d232b` | the rows offer a proof the rule of `match` does not read as `Equal` | P2 | 1 | 1 |
| `fde874d3e` | a shortcut reads a type again and drops a capture | P2 | 0 | new program |
| `3fa309250` | the analysis of code reads one event, the replay two | P2 | 1 | 1 |
| `bbdea1e1f` | a `match` waits on an index its fit reads (`fits_wait`) | P1 | 0 | 1 lib fault becomes LUS2002 |
| `3d83c708b` | a kind that waits is read as "owes nothing" | P1 | 0 | not stated |
| `a7d497b3a` | a capture keeps its path; no answer changes | O | 0 | 0 |
| `38a7891ca` | a hole's value read aside drops the captures it notes | P2 | 0 | not stated |
| `a530db3ce` | a reading that cannot wait refuses where it would | O | 0 | 0 |
| `13919b868` | the walk with a fuel names binders by the source, the signature otherwise | P2 | 1 | 2 |
| `5aee05e6b` | positivity reads a stuck `match` otherwise than conversion | P2 | 1 | 2 |
| `8fa219119` | where the error of a loop's type stands | D | 1 | 1 |
| `582c1ee5f` | the stage of hypotheses answers all or none | D | 0 | 4 lib |
| `e7c4b366e` | a name unapplied gives binders otherwise than a call | P2 | 1 | 2, and 2 lib |
| `436770761` | the environment closes before the result (`Step::End`) | P1 | 1 | 1, and 2 lib |
| `9fc365c27` | the decider of `Valid` reads bytes as they stand, the rule at their head | P2 | 1 | 2 |
| `b7cc432e7` | the rows mention again a scrutinee that is a local, not a path | D | 0 | the 1 it had opened |

| Class | Commits | Programs |
|---|---|---|
| P1 | 5, and part of `59f8ec609` | 2 |
| P2 | 11 | 11 |
| N | 2 | 2 |
| D | 3 | 1 |
| O | 2 | 0 |

Where one fix took many errors: `22663dda9` (32 errors, 31 of them in
the library and the examples), `59f8ec609` (3 programs, 13 errors) and
`bcf5d4b8f` (3 programs). Every other fix took one program or none.

### The 31 that fail

56 errors differ from the marks (`failing.md`'s reading of each).

| Class | Errors | Where |
|---|---|---|
| P1 | 1 | `arc.lus` 414, a binding by a pattern |
| P2 | 3 | `decided_errors` `told_apart`; `table` 38; `array_list` LUS9003 |
| N | 10 | group 5 (7, 3 of them in `table`), groups 2, 6 (`server_after_calls`), 11 |
| D | 11 | groups 9, 10, 14 (closed); `trace_at_an_exit`; `tagged` |
| Decision open | 2 | A and B |
| Not read to a cause | 29 | groups 7, 8, 12, `held_apart`, `trace_after_a_call`, and 21 of group 16 |

Group 7 is closed since (`build/keys-and-copies`): a second reader, the
walk of a copy, took a constructor's parameters for arguments of the call
(pattern 2). Groups 8 and 12 (3) may be P2; neither was read.

Group 6's three are closed since (`build/traces`), and each read to its
cause: `trace_at_an_exit`, the door kept a part a probe met where the
answer, found with every part open, rested on none; `trace_after_a_call`,
a call unfolded at an unknown of its list that was solved later to a
piece of a variable, where the text holds the call, so one term had two
values by when its unknown was solved (pattern 1's kind: a reading that
went on past an unknown); `server_after_calls`, the turn of a server
loop took the trace off itself and read no turn where a law was used,
where the head had taken it off already (pattern 2: a second reader).

### Pattern 1, as a question of structure

A rule meets an unknown anywhere inside it: about 440 call sites in the
four crates of the walk reach a function of the rules that may refuse
with `Refusal::Stuck` (a scan of 90 such functions; 780 if the short
names are counted). A wait passes up by `?`. Only 16 places keep one,
each a `postpone` after a probe written for its form, which asks before
the rule begins what the rule will read (`waits_on`, `sort_waits`,
`verdict_waits`, `fits_wait`, `open_binder`, `code_waits`). A wait the
probe did not foresee reaches the end of the statement (`blame_ended`,
LUS9003). So each probe is a second reader of its rule: pattern 2 inside
pattern 1.

Each form was run with a local whose type the next statement fixes
(`y = make(); <form reading y>; z: T = y;`); the programs
`*_fixed_later.lus` of `tests/` hold the table now, and say:

| Form | Now |
|---|---|
| a lambda, constructor, tuple, list, number or name unapplied against an unknown type; a field; a call; a `match` on constructors, on an index or by a default branch alone; arithmetic; a comparison; a type written; a jump; a call of a loop that comes back; an end where paths meet; the end of a lambda | kept, a `Step` each, and accepted |
| `y.dereference`; `decide(y)` | kept (`Step::Path`, `Step::Decide`), and accepted |
| a binding by a pattern, with `else` or not; a local with a cell, as one indexed or whose `.pointer` is taken; `mutable y[i] = v`; `mutable y.f = v`; a loop that carries `y` | decided for the rest of the block: read where the statement ends, or the loop begins, LUS2002 where open (syntax.md, Unification) |
| a binding `x = y`, a write to a local, a block, a tuple type or function type over `y`, a loop that does not carry `y`, `y` as an entry | no head read; accepted |

What faulted was not a rule over walked parts: a trace of where each
wait was made found the checker deciding what it writes for the rest of
the block (`places::has_cell`, `places::taken`, `places::own_address`,
`loops::used_once`, `tags::in_cell`). Waiting there is circular, since
the statement that would fix the type is read under what is decided.
The text now says such a decision is read where its statement ends
(syntax.md, Application, Unification), and the five read through one
door, `stages::decided_for_the_block`, listed in `BOUNDARIES`; a binding
reads what its split reads by `rows::split_waits`, the question a
`match` asks before it keeps its step.

No keeper sits above a form. Only the door of a loop's head reads again
(`heads.rs`, `where_it_stands`), and only `pressed` forces at a boundary.

A `Step` variant is a hand copy of the arguments of the function that was
running: all ten are (`go_on` calls `call`, `project`, `match_on`, ...).
A new one touches the enum, `postpone`, `go_on` and `decided`, which
must name every variant, and `ends_its_path` and the two `matches!` of
`take_up_alone`, which do not. It also needs a probe, a function to take
it up, a `postpone` site and a line of `WAITS`. That is nine or ten
places. Three of them the compiler would not catch if they were missed.

The references:

- Agda keeps a problem and a meta for its term
  (`TypeChecking/MetaVars.hs`, `postponeTypeCheckingProblem`). Its
  problems are six kinds (`Monad/Base.hs`, `TypeCheckingProblem`), two
  holding a continuation (`CheckArgs`, `DisambiguateConstructor`). Each
  rule asks `ifBlocked` at its head and postpones `CheckExpr`, which
  checks the expression again from its head (`Rules/Term.hs`). A blocked
  reading deeper is a `patternViolation`, which only `catchConstraint`
  turns into a constraint (`Monad/Constraints.hs`). Read. That an
  uncaught one is an internal error is recalled, not read. This is the
  structure here: one variant per form, and a wait that meets no catcher
  is a fault.
- Lean 4 catches `Exception.postpone` where any term is elaborated.
  There it restores the whole state and keeps the syntax, which it
  elaborates again from its start (`Term/TermElabM.lean`,
  `elabUsingElabFnsAux`, `s.restore`, then `postponeElabTermCore`;
  `SyntheticMVars.lean`, `resumePostponed`). Read. No form can lack a
  keeper. The price is the redo, against "wait in place of doing again".
  Here a whole-part attempt also clashes with two rules: a walk woken
  inside an attempt is not taken up (`Floor`), and every part's end
  drains what woke (`part_ends`).
- Idris 2 delays an elaborator as a closure under a new hole
  (`TTImp/Elab/Delayed.idr`, `delayElab`), taken up by priority. Read.
  A closure needs no variant per form, but each caller still chooses to
  delay.
- rustc keeps pending obligations as data, each stalled on its inference
  variables, and processes them in rounds
  (`rustc_trait_selection/src/traits/fulfill.rs`, `process_obligation`,
  `stalled_on`). Read. A head read in type checking does not wait.
  `structurally_resolve_type` makes what progress it can, then refuses
  (`rustc-dev-guide`, `normalization.md`). Read in the guide. Nothing
  there is a walk kept.

None of these makes a reader with no keeper impossible to write. What
serves here is the door above for what a statement decides, and a
`Step` for each form that may wait; what would remove the probes of the
steps is in **The steps of the walk as rules written as values**, under
what remains that no failing program shows.

### Pattern 2, as a question of structure

The proposers: the deciders (arithmetic, decided equality and
congruence, judgments, contents, `Valid`, disjunction, cases,
conditional rules, contradiction), the search for tokens (address,
cut, mend, moves, pieces, relation), the stages (one value, the table,
hypotheses), the rows, the meetings, the walk with a fuel, the lambda of
a name unapplied, the environment, casts, the heads of loops, traces
taken off a log. About 25 modules. Beside them stand the second readers
in the rules themselves: positivity beside conversion, and the analyses
of the replay.

Where proposer and rule read through different functions, a defect was
shown: 15 places, the 11 fixed and the 4 open. They sit in 13 modules.
Only decided equality, contents and the search for tokens showed it
twice. Whether the other proposers read through their rule's reader was
not read, so their count is not known.

No one door serves them all. Each rule reads something else (a path, an
`Equal` at its head, bytes at their head, the binders of a signature).
What serves is the form the fixes already took: the rule's reading is one
function, and it returns a value the proposal is built from (`Settled`,
`ByConstructors`, `equal_sides`, `of_signature`, `binder_names`,
`path_of`). It is worth applying to a proposer when a group touches it,
first to the three that showed the defect twice. The earlier judgment
holds: there is no single structural fix.

### What was done

1. A program per form (`*_fixed_later.lus`).
2. What a statement decides for the rest of its block read where it
   ends, through one door; `library/arc.lus` 414 says LUS2002 for `q`
   now, where it faulted.
3. `.dereference` and `decide` keep their wait.
4. The groups of `failing.md` stay one by one: their causes are
   distinct. Pattern 2 per proposer, when a group touches it.

