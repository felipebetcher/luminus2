# What remains between the compiler and `language/`

Checked at `8053e4ee6`; group 1 was closed at `59f8ec609`, where the net
and the programs that fail were run again. The programs that fail, each with its cause, are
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
| Programs of the net | 739, 38 fail on `build/captures` |
| Groups of `failing.md` | 14 of one cause each (2 to 15), and one of single errors of the library and the examples |
| Programs that are faults (LUS9003) | 2 of the 13, with another session; 11 no longer fault, 9 of them pass |
| Programs that wait on a decision of the owner | 2: `traits/declared_ahead.lus` (decision B), `usage/class_errors.lus` (decision A) |
| Programs whose own text is wrong | 1 line: `operators/unapplied_with_a_linear_state.lus` 33 |
| Kept out (`KEPT_OUT`) | 7 |
| Waits of the meetings (`tests/meetings/waits.txt`) | 29 |
| `rules_have_programs` | 5 rules |
| `sections_have_refusals` | 30 pairs |
| Decisions open | 22: A, new; B, which was decision 15; and the other 20 listed at `fbd24043f` |

## The groups in order

First what another group or a program of two groups waits on, then the
programs opened for the effort. "Opens" is the programs that pass with
that group alone; "with" names the programs that pass once two are done.

| # | Group | Opens | With | Effort |
|---|---|---|---|---|
| 2 | Captures | 1 | | the evidence of the facts of a capture, part of the term (below) |
| 3 | A name standing unapplied | 1 | `flag.lus` (and 4), `arc_shared.lus` (and 9) | one function |
| 4 | The environment of a lambda its result needs | 1 | `flag.lus` (and 3) | one module |
| 5 | What a run reports | 2 | `class_errors.lus` (and decision A), `table.lus` (and its fault) | structural: the check of a definition goes on past an error |
| 6 | Traces taken off a log | 3 | `system.lus` (kept out) | the door of a step that cannot wait; a law in a server turn |
| 7 | The copy of `array_list.new` at its keys | 2 | | not read |
| 8 | A fact of a branch in a lambda's hole | 2 | | not read to its site |
| 9 | A local with an address of a type not `free` | 1 | `arc_shared.lus` (and 3) | one module |
| 10 | An index through a field whose type names a field before it | 1 | `array_list.lus` (and 16, its fault) | one module |
| 11 | `[.Uninitialized; n]` where code runs | 1 | | one function |
| 12 | A rule of a goal with conditions | 1 | | not read to its site |
| 13 | Decided equality at a proposition | 1 | | two deciders |
| 14 | A `match` where a type is written | 1 | | one walk |
| 15 | An instance declared ahead | 1 | | after decision B |
| 16 | The library's single errors | 6 alone, `logical.lus` with 2 | `arc`, `array_list`, `linked_list` with the faults | each to read |

So 24 of the 44 pass with groups 2 to 15 and decision A and B; 7 more with
group 16 (`logical.lus` with group 2); the 13 with faults need the other
session too, and 4 of them a group here as well (`table`, `arc`,
`array_list`, `linked_list`); `operator_before_its_instance` waits on its
fault alone, and `padding_read.lus` says one error of a cause of its own
besides its fault.

### The first five, to start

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

**3. A name standing unapplied.** Program:
`operators/unapplied_with_a_linear_state.lus`, after its line 33 is
written against `spawn` as it is. File: `luminus_checker/src/expression.rs`,
`unapplied`. Text: values.md, A name standing unapplied: the lambda over
the binders of the type expected "calls it with every argument". The
lambda's call names each argument by its binder, every binder of the type
expected, not only those that write no default, and not by place. Must
not: match the names of `start`, `spawn` or `run`.

**4. The environment of a lambda its result needs.** Program:
`concurrency/content_found_by_fill.lus`; with 3, `examples/flag.lus`.
File: `luminus_checker/src/environment.rs`, `within`. Text: syntax.md, A
lambda's environment. A field the lambda's result leaves out is found by
the search with the tokens of the scope around reachable through the
environment, so the type of `Kept` is solved once the result is whole,
not before the end meets the result. Must not: walk the body a second
time; name `fill`, `create` or `Ticket`.

**5. What a run reports.** Programs: `elaboration/errors_apart.lus`,
`actions/local_with_an_address.lus`; with decision A,
`usage/class_errors.lus`. File: `luminus_checker/src/definition.rs`, and
the end of a statement (`statement_fails`). Text: errors.md, What a run
reports. A statement that fails stands for what follows as the value of
the type it declares, so the next statement is checked; the faults the
count logged in a statement are said before an error that rests on them;
a binder whose type reads a binder that failed, and what reads a failed
definition's value, are not checked. Must not: check the definition again
from the start after an error (a second pass); hide an error by a list of
codes; let a block with an error be admitted.

**6. Traces taken off a log.** Programs: `loops/trace_at_an_exit.lus`,
`loops/trace_after_a_call.lus`, `loops/server_after_calls.lus`. Files:
`luminus_checker_asking/src/heads.rs`, `where_it_stands`;
`log_entries.rs`, `layer`, `taken_off`; `luminus_checker/src/servers.rs`.
Text: syntax.md, Where paths meet, Logs; values.md, How it ends, 4. The
door keeps only the parts the answer rests on (a reading that holds with
every part open, `AsItStands`, keeps none), and a server turn is read
where the taking off read a law of the monoid, with the cast the head
writes for that law. Must not: special-case `append` or `Effects` by name
(the monoid is the log's, `#[log]`); accept the turn without the cast the
rules check.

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

**A call of a loop that comes back, walked before an exit makes the
loop's type** (`language/values.md`, `loop`, In erased or tracked code).
The text says it waits for the type. The compiler reads the type at the
call, where the rule of the call reads the class of the loop's result
(`luminus_checker`, `loops.rs`, `comes_back`). Unlike a jump, the call binds
the written variables for what follows it, so it cannot be kept as a step
that ends its path: keeping it needs the type of its result, the join
point's result at its arguments, opened in front before the call is made,
and `call_join` builds those arguments only as it calls. It would take the
arguments built apart from the call, and a step that reserves a place and
opens the placeholder at that type.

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
7.1 group 12; 8.1 group 11; 9.1, 9.2 group 6; 12.1 group 5; 12.7 group 13.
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

- **A.** For a name declared ahead, `kept_ahead: Resource;` then
  `kept_ahead = make(...)`, where is LUS2031 said? syntax.md, The top
  level: "No top-level name, defined or declared, holds a value of class
  `linear` or `tracked` by its type as applied (LUS2031)"; errors.md: "an
  error in a forward declaration and one in its definition, which are two
  places". The compiler says it at the declaration, which writes the type;
  `class_errors.lus` marks the definition. Recommended: the declaration,
  and the mark moves.
- **B.** A block between the declaration of an instance and its
  definition that reads the table without naming either. tokens.md, From
  where an instance counts: "a block reads the instances of the blocks
  that stand before it" against "An instance declared ahead [...] counts
  from its declaration, so a definition that reads it before its body is
  written is a cycle". The compiler takes the first (LUS2002,
  `traits/declared_ahead.lus`, `used_early`); the second needs the order
  of blocks to put the instance's block at its declaration.

The twenty listed at `fbd24043f`, of which none was settled since: the
text changed in four commits (`4309497cf`, `8ea3ae1be`, `18fe70873`,
`561817852`), on the scrutinee of a `match`, the result of a constructor,
a role before a forward declaration and `Plain`, which touch none. Decision
15 is B above. Probes run again answer as recorded for 1 (LUS4023 and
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

`sections_have_refusals`, 30 pairs: `tokens.md#the-search-for-tokens`
LUS4005 is `tokens/opened_not_full.lus`, which passes now: its LUS4005
is the hole of `Full` the opening of a content asks (tokens.md, Cutting
and mending), said by the decider of `Full`, which names
`proofs.md#contents`.
The other 29 are refused by a program whose diagnostic names another
section, decision 20: concurrency.md#atomics LUS3001; library.md#main
LUS4001; library.md#the-stack LUS4006, LUS4019;
memory.md#a-cell-and-its-content LUS2024; memory.md#a-variant-in-a-cell
LUS3002; memory.md#arrays LUS6002; memory.md#the-length-of-a-content
LUS3001; memory.md#floats LUS2029; proofs.md#decided-holes LUS4001;
proofs.md#valid LUS3002; proofs.md#the-classical-module LUS2029, LUS4003;
syntax.md#definitions LUS2001; syntax.md#inductive-types LUS2018;
syntax.md#functions LUS2014, LUS4001; syntax.md#match LUS4001;
syntax.md#blocks LUS2001; syntax.md#where-paths-meet LUS4001;
syntax.md#tuple-types LUS2059; theory.md#where-marks-are-written LUS2001,
LUS2019, LUS4001; tokens.md#the-search-for-tokens LUS2002;
values.md#literals LUS4001; values.md#loop LUS2001, LUS2012, LUS4001.
