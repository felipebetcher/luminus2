# The rules of `language/` against the compiler

One row per rule of `language/`, at `e30b22be4`: the places of the
compiler that decide it, its state, and how that was found. The table is
below the summary, file by file.

## Summary

### Counts

The enumeration of `coverage.rs` gives **310** rules. A state `parser` is
added for the grammar, which the parser decides. Where a rule is both
decided in several places and missing a case, it is counted `partial`.

| File | `rules` | `checker` | `several` | `partial` | `absent` | `parser` | `no verdict` | `backend` | total |
|---|---|---|---|---|---|---|---|---|---|
| theory.md | 22 | 0 | 7 | 1 | 0 | 0 | 0 | 0 | 30 |
| syntax.md | 23 | 36 | 16 | 4 | 0 | 9 | 3 | 0 | 91 |
| values.md | 19 | 20 | 6 | 1 | 0 | 0 | 0 | 0 | 46 |
| tokens.md | 2 | 24 | 2 | 1 | 0 | 0 | 0 | 0 | 29 |
| memory.md | 19 | 5 | 4 | 0 | 0 | 0 | 1 | 0 | 29 |
| proofs.md | 36 | 4 | 2 | 0 | 0 | 0 | 1 | 0 | 43 |
| concurrency.md | 10 | 0 | 1 | 0 | 0 | 0 | 2 | 0 | 13 |
| library.md | 1 | 3 | 1 | 1 | 0 | 0 | 1 | 0 | 7 |
| compilation.md | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 8 |
| errors.md | 0 | 5 | 0 | 2 | 0 | 0 | 0 | 0 | 7 |
| README.md | 3 | 0 | 0 | 0 | 0 | 0 | 4 | 0 | 7 |
| **total** | **138** | **97** | **39** | **10** | **0** | **9** | **12** | **5** | **310** |

After the second pass and the reading of `proofs.md#contents` and
`#contents/filled` on `rules/open-items`, **67** rows are `read` (the code
of each place named was read, the body and not only the comment) and
**242** `searched` (found by search, the comments read, the bodies not read).
22 probe files ran, one per rule, under `probes/`.

**What changed in the second pass.**
- The compiler's own list of what it lacks is whole: 19 sites of LUS9004,
  10 gaps and 9 fallbacks (section below).
- `memory.md#access`, `proofs.md#contents/full`: the claim that the two
  readers of "a content is full" disagree is now shown by a probe.
- `theory.md#rules`, `syntax.md#match/a-path-that-has-ended`: the claim
  that the count and `meetings.rs` disagree on a path ended at a call of
  a join point was **not** shown; both agree on the two programs tried.
- `values.md#operators/where-an-operator-stands`: of its five LUS2016
  sites, one gives the rule's verdict; the four others answer "no
  statement stands to bind in front", the question of concept 1, under
  another code than LUS4021.
- `syntax.md#modules-and-visibility`: the predicate "a constructor of
  this type is hidden" is written twice (`private_constructor` and inline
  in `checker/src/expression.rs:1825`).
- `syntax.md#application/holes`: a hole in a runtime position is refused
  even where unification fixes it, which the left-out binder of
  `what-is-left-out` is not: the same question, two coverages.
- The 97 `checker` rows are split (section below): 71 proposals the rules
  then decide, 15 names, modules and reports, 11 verdicts given by the
  checker alone.
- No state changed in pass two beyond the probes above; the 110 rows in
  state `rules` that are still `searched` were not read against their
  text (What was not done).

### What is left to build (`absent` and `partial`), by theme

**How a loop ends.** The five ways the text accepts are read. The
library's `lock` is still written `unbounded`, since a lock that serves in
no order is no turn that waits; and `read` and `recv` of `system.lus`
write a `.Read` event where they fail, which the text says is none, though
no program meets it (`scratchpad/specification/failing.md`).
- `library.md#roles` (the roles the text lists that the table lacks, each
  read by its type alone)

**Forms that are LUS9004.** Shown by a probe:
- `syntax.md#application/constructors`: a step after a constructor with no
  type, `.Some(value = 1).value`, is LUS9004 where the text says LUS2025
- `syntax.md#definitions/attributes`: `#[log]` before a forward
  declaration
Not shown by a probe (the code names them):
- `values.md#operators/propositions-over-numbers`: "`!=` deciding two
  numbers" (`checker/src/operators.rs:973`)
- `tokens.md#the-search-for-tokens/a-request-that-waits`: `waits_not_yet`
  (`checker_asking/src/unify.rs`), a part that cannot wait yet
- the rest of the compiler's own list (section below, 12 gaps in all):
  `constant` in a part whose type was found late (`expression.rs:898`),
  a step after `Self(...)` (`expression.rs:1524`), an inferred measure
  that read an unknown (`measure.rs:710`), and the requests of the search
  that must wait where no statement can hold their moves: at a meeting,
  where nothing runs, in a mended field, in a reinterpreted cell
  (`checker_tokens/src/lib.rs:942,961`, `waiting.rs:156,171`,
  `pieces.rs:709`, `reinterpreted.rs:409`)

**Budgets.** `#[budget(n)]` is read and placed, and no stage reads it.
- `errors.md#limits`, `syntax.md#definitions/attributes`

**A rule decided only when its input is known early.**
- `syntax.md#application/what-is-left-out`: "a binder that runs is never
  found". Probe: `f(T = u64)` is LUS2008, but `f()` where the type
  expected fixes `T` and `x` is accepted: the runtime binder `x` was found
  by unification. The checker asks the class of the binder where the call
  is walked (`checker_tokens/src/called.rs` `left_out`), and again only for
  an unknown still open at the end (`stages.rs`). No rule checks it.

**Universe levels of the program.**
- `theory.md#universes/blocks`: the levels the type of a cell of static
  memory names are read as new levels at each mention
  (`levels/src/variance.rs`, `Irrelevant`), and no check over the whole
  program was found. Reading only; no probe.

**What a run reports.**
- `errors.md#what-a-run-reports`: a forward declaration that failed
  (LUS9004) makes its definition LUS1007, an error resting on the first.

### Several places for one question, by concept

Ranked by the number of places. For each: the place the others should
ask, what each other place does that it does not, and whether two were
shown to give two answers. "Read" or "searched" says how each was found.

1. **Whether code runs here, and whether a statement stands to bind in
   front** (15 places). The place to ask: the rules' standing of the
   count, `count/src/layer.rs` `nothing_runs_here` (read), which
   `count/src/log.rs` `nothing_runs_since` and `called` use for LUS4021
   (read). Others: `typing/src/call.rs:863` (a look that is no term,
   read); `count/src/replay/runs.rs` (searched). The checker asks instead
   whether a statement in front can be taken or bound:
   `checker/src/front.rs:142`, `loops.rs:675`, `writes.rs:663,671`
   (LUS4021, read) and `checker/src/operators.rs:596`, `cells.rs:381`,
   `places.rs:836`, `records.rs:370` (LUS2016, read): one question, two
   codes. **Whether a binder that runs was given** is the same question
   for a binder: `checker_tokens/src/called.rs` `left_out` (LUS2008 where
   the class is known at the call, read), `checker_tokens/src/stages.rs:944-958`
   (LUS2008, LUS2021 for an unknown still open, read),
   `checker_asking/src/unify.rs` `hole_runs` (LUS2021, read). **Shown to
   disagree**: probe `syntax-application-what-is-left-out.lus` (a binder
   that runs, found by unification, is accepted); probe
   `syntax-application-holes.lus` shows a hole refused in the same shape.
   One place: the rules, told which arguments the source wrote, refuse at
   the end of the statement a binder held in the program that the source
   did not write; and "no statement in front" is one function with one
   code.
2. **Where a mark or `constant` may stand** (10). The place to ask:
   `conversion/src/class.rs` `refuses`, `changed_by` (read), through the
   count's obligations, `count/src/log.rs` `judge` (read). Others:
   `typing/src/declarations.rs` `stated_class_fits` (read);
   `Wrong::KeyOutOfPlace` (searched); the checker's `expression.rs`
   `holding_out_of_place` (a mark before a value, read), `expression.rs:884`,
   `functions.rs:274`, `local.rs:303,674`, `definition.rs:871` (the
   positions of `constant`, read). Each takes a position the others do
   not; not shown to disagree.
3. **Whether a path has ended, and whether a value reaches it** (6). The
   place to ask: `count/src/replay.rs` (`never_returns`, read lines
   900-1110). Others: `checker/src/meetings.rs` `ended_since` (read),
   `checker/src/statements.rs` `contradiction_bound` (read),
   `checker_tokens` `contradicts`, `refuted_in_front` and the `unreached`
   counter of `checker_tokens/src/layer.rs` (searched). The disagreement
   read from the code (a join point that never returns) was **not shown**:
   probe `syntax-match-a-path-that-has-ended.lus`, both agree.
4. **Whether a content is full** (5). The place to ask: the decider of
   `Full`, `checker_search/src/contents.rs` (read at `not_full`). Others:
   `checker/src/cells.rs:404-427,700-717`, `checker/src/tags.rs:70-85`
   (read: they accept only a content written `.Initialized(v)`),
   `checker_tokens/src/mend.rs:176` (searched). **Shown to disagree**:
   probe `memory-access-full-where-nothing-runs.lus`, a cell full by
   `Full(c)` is read where code runs and refused LUS4005 where nothing
   runs.
5. **A value that holds tokens opened outside its module** (LUS4022, 5).
   The place to ask: `checker_asking/src/unify.rs` `private_constructor`
   (read). `checker/src/records.rs:127,272` and `checker_tokens/src/lib.rs`
   `held_where_hidden` call it (read); `checker/src/expression.rs:1825-1845`
   writes the same predicate again inline (read); `CheckerState::may_write`
   asks of one constructor, for building (read). The two predicates
   differ (any constructor hidden, or this one); not shown to disagree.
   The checker's alone, by design.
6. **Termination said twice** (5). The place to ask: the rules' check
   where the block ends, `rules/src/termination.rs` `stated_termination`
   (read: comment and signature). Others: `checker_state/src/termination.rs`
   (LUS5001, LUS5003 from the same log, read lines 225-300), LUS5005 at
   `checker/src/measure.rs:729,1289` and `loops.rs:861` (searched). A
   disagreement would be LUS7001, never an acceptance.
7. **`.pointer` or an index on what is no place** (LUS2038, 4):
   `checker/src/cells.rs:557`, `places.rs:849,859`, `typing/src/cells.rs:559`
   (searched).
8. **A constructor with nothing to give its type** (LUS2025, 4):
   `checker/src/ends.rs:202`, `expression.rs:429,1374`,
   `checker_tokens/src/called.rs:479` (read at `expression.rs:429` only),
   and LUS9004 at `expression.rs:1108` for the case the four miss (probe).
9. **A module where a value is asked** (LUS1010, 4):
   `checker_state/src/resolve.rs:121,173`, `checker/src/expression.rs:1326,1331`
   (searched).
10. **A rule of computation stands** (3): `writer/src/rule_stands.rs`; the
    home-file condition and the order between modules in
    `checker/src/definition.rs:330-400` (read); `conversion/src/computation.rs`
    (searched). The checker asks `rule_stands` after admission; no
    judgment of `block_ends` asks it. One place: a judgment where the
    block ends, given the order as data.
11. **Data taken out of a proof** (3, read): `typing/src/forms.rs`
    `projection`, the binding by a pattern (`forms.rs:1515`,
    `gives_a_proof`), `typing/src/proposition.rs` `match_reads`. Probe
    `theory-rules-4-singleton.lus`: no disagreement.
12. **Whether a block has a value** (3, read): `checker/src/statements.rs:300`,
    `paths.rs:454` `broken`, `checker_tokens/src/called.rs` `no_value`.
13. **A declared former is not injective** (3, searched); **`main`** (3,
    read: `typing/src/main_type.rs`, `checker/src/root_module.rs`,
    `cli/src/check.rs:971`).
14. Two places each (searched unless said): inversion; a default on what
    runs (LUS2022); a literal that fits (LUS2015, read); masks; LUS5002.

### Rows in state `checker`

Split in its own section below: 71 are proposals the rules then decide
(the design), 15 are names, modules and reports, and 11 give the text's
verdict with nothing below to refuse a wrong acceptance: the visibility
of constructors (three rows), the order and names of entries (two),
LUS2037, LUS2016, the positions of `constant`, the coherence of the
table of instances, LUS4020 of the search, and the cell of a local with
an address. Beside them, in other states: the left-out binder that runs
(`what-is-left-out`, shown wrong) and holes.

### What was not done

- Step 4 of the second pass is mostly not done. The rows in state
  `rules` that are `searched` (about 110) were not read against their
  text sentence by sentence. A few were probed for their "every" and
  "any" (eta, arithmetic, offsets of `Natural`, rule 5, the levels'
  example), and each probe passed. Their state rests on the comments.
- Not read: `conversion/src/convert.rs`, `conversion/src/reading.rs`,
  `checker_search/src/equality.rs`, `checker/src/rows.rs`,
  `checker_asking/src/heads.rs`, and `checker/src/meetings.rs` past
  `ended_since` and the `End` type.
- Concepts 7, 9 and 13 are still `searched`.
- No program was found for the gaps of LUS9004 at
  `checker/src/expression.rs:898,1524`, `operators.rs:973`,
  `measure.rs:710` and the five of the search for tokens.

## The compiler's own list of what it lacks (LUS9004)

Every place that reports `NotBuiltYet`, found by `grep` for `not_built(`,
`waits_not_yet(` and `Code::NotBuiltYet` outside the tests, at
`e30b22be4`: 21 sites, 19 since a `type` with a declared type is built
(`tests/inductive/declared_types.lus`); the lines of `definition.rs` are
those after it. Each was read. `todo!` and `unimplemented!`
appear nowhere in the compiler. A site is a **gap** where a program the
text accepts reaches it, and a **fallback** where only a tree the parser
does not give reaches it (an `Error` node, or a form the parser refuses
before).

| Site | Form refused | Rule of the text | Kind |
|---|---|---|---|
| `checker/src/definition.rs:803` | `#[log]` before a forward declaration | `syntax.md#definitions/attributes` | gap: probe `syntax-definitions-attributes.lus` |
| `checker/src/definition.rs:1119` | a statement of a block at the top of a file | `syntax.md#definitions` | fallback: the parser says LUS0005 first |
| `checker/src/definition.rs:2411` | a field of a constructor that is no binder (`...` or a bare name) | `syntax.md#inductive-types` | fallback: `BinderForm::Variadic`, `Given` and `Error`; the parser allows `...` only in an external's type |
| `checker/src/signatures.rs:182` | a binder that is `...` or an error node in a written signature | `syntax.md#functions` | fallback, as above |
| `checker/src/statements.rs:669` | a statement of the top level in a block | `syntax.md#blocks` | fallback: LUS0005 first |
| `checker/src/expression.rs:434` | an expression the walk does not infer: only `Expression::Error` reaches the arm | `syntax.md#grammar` | fallback |
| `checker/src/expression.rs:898` | `constant e` in a part whose type was found late (`front::constant` fails) | `values.md#constants-and-keys/grammar` | gap: a program was not found |
| `checker/src/expression.rs:1108` | a step after a constructor written with no type, `.Some(value = 1).value` | `syntax.md#application/constructors` (the text says LUS2025) | gap: probe `syntax-application-constructors.lus` |
| `checker/src/expression.rs:1524` | a postfix after `Self(...)`, a member at closed locals called | `syntax.md#inductive-types/a-type-inside-another-value` | gap: a program was not found |
| `checker/src/expression.rs:1709` | a postfix after an operand that is no step, call or `.(`: only `Postfix::Error` | `syntax.md#grammar` | fallback |
| `checker/src/operators.rs:369` | an operation with no operand | `values.md#operators` | fallback: the parser gives none |
| `checker/src/operators.rs:432` | an operation of one operand | `values.md#operators` | fallback |
| `checker/src/operators.rs:649` | a chain of arithmetic with no operand, inside a comparison | `values.md#operators` | fallback |
| `checker/src/operators.rs:973` | `!=` deciding two numbers where no relation is found and the domain is a number system | `values.md#operators/propositions-over-numbers` | gap: probe `values-operators-propositions.lus` did not reach it |
| `checker/src/measure.rs:710` | an inferred measure whose column read an unknown not solved yet | `values.md#loop/how-it-ends` | gap: the measure is searched where its part ends and cannot wait |
| `checker_tokens/src/lib.rs:942` | a request at a meeting that must wait on an unknown | `tokens.md#the-search-for-tokens/a-request-that-waits` ("Where paths meet ... the error is LUS2002") | gap: no statement to reserve the moves in |
| `checker_tokens/src/lib.rs:961` | a token found now (`found`) whose request must wait | `tokens.md#the-search-for-tokens/a-request-that-waits` | gap |
| `checker_tokens/src/waiting.rs:156,171` | a request that must wait where nothing runs, or where no statement has begun to reserve in (`may_reserve`, `keep_moves`) | `tokens.md#the-search-for-tokens/a-request-that-waits` | gap: the text has a request wait in any position |
| `checker_tokens/src/pieces.rs:709` | a proof of a field of a mended record that waits on an unknown | `tokens.md#the-search-for-tokens/by-field` | gap |
| `checker_tokens/src/reinterpreted.rs:409` | the proof of a move of a cell at another type that waits on an unknown | `tokens.md#the-search-for-tokens/bytes` | gap |

So the compiler names ten gaps and nine fallbacks. The gaps are of
four kinds: a form of a definition (`log` ahead), a step after a constructor or after `Self`, one comparison of
numbers, and the places where something must wait on an unknown and the
checker cannot wait there (`constant` found late, the measure, five of
the search for tokens).

## The rows in state `checker`, split

97 rows. The question for each: where the checker gives the verdict the
text states and a wrong answer would be accepted, is there a rule of the
rules crates below it that refuses? A refusal the checker gives wrongly
is a defect too, but it never makes an invalid program stand; the
finding is the acceptance nothing checks.

**The checker proposes, the rules decide (the design; 71 rows).** What
the checker writes is typed, counted and admitted by the rules, so a
wrong proposal is refused below it.

- The search for tokens, every lead of `tokens.md#the-search-for-tokens`
  but those named below: each move is a call of the library or a rule
  (`typing/src/divided.rs`, `cell_views.rs`), typed and counted.
- Meetings and loops: `syntax.md#where-paths-meet` and its seven leads,
  `syntax.md#match/tokens`, `values.md#loop/written-variables`, `calls`,
  `exits`, `tokens`, `the-carried-type`, `what-is-written`: each end gives
  its value through the rules, each call is checked against the join
  point's telescope, and a token one path drops is LUS4001 of the count.
- `syntax.md#match/rows`, `patterns`, `as`, `the-motive`: the tree is the
  rules' `match`, one level at a time; a value no row takes is the rule's
  `MissingBranch`.
- The operators and literals: `values.md#literals`, `literals/strings`,
  `operators`, `at-which-type`, `floats`, `addresses`, `propositions`,
  `deciding-a-proposition`, `numbers`, `a-name-standing-unapplied`,
  `hoisting`, `tokens.md#traits-and-instances/operators`,
  `a-trait-with-a-type-in-it`, `memory.md#vectors`: the checker writes a
  call; the rules type it.
- The table of instances: `tokens.md#traits-and-instances/the-table-of-instances`,
  `from-where-an-instance-counts`: an instance given is checked as a key.
- Calls and lambdas: `syntax.md#application/the-callee`, `_-at-a-call`,
  `a-proposition-left-out`, `_-in-a-signature`, `a-written-log-where-one-is-found`,
  `some-value-of-a-type`, `lambdas`, `a-constructor-with-its-type`,
  `syntax.md#functions`, `functions/a-lambdas-environment`.
- Types: `syntax.md#inductive-types/a-type-inside-another-value` (admitted
  by shape), `parameters-and-indices` (read: `typing/src/declarations.rs`
  `constructor` checks that each result is the former at its parameters,
  as variables, `is_former_at`).
- Proofs: `proofs.md#decided-holes/when`, `failure`,
  `decided-equality/fixed-arguments`, `equal-types` (every cast typed).
- Memory: `memory.md#paths`, `at-an-index`, `the-record-of-a-field`
  (reads and writes are calls of `memory.lus`, or rules of a cell).
- `values.md#constants-and-keys/the-address-of-a-constant`, `library.md#the-stack`.

**Names, modules and reports (15 rows): the checker's by the text.** The
text and the architecture put names, paths and visibility outside the
rules, and errors.md is about the run: `syntax.md#definitions`,
`functions/self-in-a-lambda`, the six rows of
`syntax.md#modules-and-visibility`, `library.md#system-library`,
`system-library/the-target`, and the five rows of `errors.md`. No rule
can be below them as the architecture stands. They are listed apart, not
as findings, but the first one below is of this family.

**The checker alone gives the verdict, and nothing below refuses a wrong
acceptance (11 rows: the findings).**

| Rule | Verdict given by the checker alone | What the rules would have to be shown to decide it |
|---|---|---|
| `tokens.md#private-constructors`, `tokens.md#the-search-for-tokens/opening`, `building` | that no value of a type with a hidden constructor is built or opened outside its module (LUS1005 by `may_write`, LUS4022 in four places, two predicates, one copied inline) | the module the block in work is of, and the `public` bit of each constructor, so that the rule of a constructor and of a `match` refuse one of another module. The architecture says this rests on the checker by choice. |
| `syntax.md#application/one-order`, `names-at-a-callee-that-runs` | the order and the names of the entries (LUS2058, LUS2059, LUS2055, LUS2009) | the entries as written, in order, with their names, beside the binders each fills: a rule over the source, which the rules never see. |
| `syntax.md#inductive-types/parameters-left-out` | LUS2037, a parameter and a field of one name | the names of the binders and fields: names are not in the terms. |
| `values.md#operators/where-an-operator-stands` | LUS2016, an operator at a type that is no number where code runs (`checker_asking/src/instances.rs:357`) | that a call was written by an operator (one bit on the call the checker writes) and the backend's table of instructions; then "an operator call where code runs at a type with no instruction" is a rule. |
| `values.md#constants-and-keys/grammar` | where `constant` may stand (LUS2018, five places of the checker) beside the rules' `KeyOutOfPlace` | the position of the `constant` as data of the term (a binder of a definition, a result, or neither), which the term already carries as the bit of a binder. |
| `tokens.md#traits-and-instances/coherence` | two instances of one trait at one former in a module (LUS1007) | the slot each `#[instance]` declares, by the head of its type, kept by the block: then two in one slot is a lookup of the admission. |
| `tokens.md#the-search-for-tokens` (LUS4020 several answer, the search never guesses) | that a request answered by several tokens is refused rather than answered by one | the candidates; the rules type the one chosen and cannot see the others. Not a soundness question: any token that answers is a valid choice. |
| `memory.md#a-local-with-an-address` | that a local whose `.pointer` is taken has a cell, made and ended by the checker | the cell is built in and trusted by the text (`README.md#what-is-trusted`); the rules type the access it gives. |

Two more verdicts of the checker alone are rows in other states, because
they are also partial or several: `syntax.md#application/what-is-left-out`
(a binder that runs found by unification: probe shows a wrong
acceptance) and `syntax.md#application/holes` (refused correctly where
the left-out binder is not). Both need the same thing shown to the
rules: which arguments of a call the source wrote. With that, "a binder
held in the program that the source did not write" is one rule where the
statement ends.

## How the table was made

- The rules are those `compiler/crates/luminus_cli/tests/coverage.rs`
  enumerates (`Language::read`), at `e30b22be4`. Its code was copied
  as it stands into a program of its own and run over `language/`: it
  gives **309** rules, not 659. Per file: README.md 7, compilation.md 8,
  concurrency.md 12, errors.md 7, library.md 7, memory.md 29, proofs.md
  43, syntax.md 91, theory.md 30, tokens.md 29, values.md 46. A rule is
  coarse: `theory.md#rules` alone is 164 lines of text, six numbered
  rules. A state of `partial` names the sentence that has no code.
- **Places** are `crate/src/file.rs` with the function. A crate prefix
  `luminus_` is left out. Line numbers are those of `e30b22be4`.
- **How**: `read` means the code of each place named was read, the
  function body and not only its comment. `searched` means it was found
  by search, its comment read, and the body not read through. A
  comment or a `CLAUDE.md` was not taken as evidence that a rule is
  built: a row says `built` only where the code was read or a probe ran.
- **Probes** are under `scratchpad/health/probes/`, one file per rule,
  each checked alone with `compiler/target/debug/luminus check --root
  std=library FILE`. The row says what the compiler answered.

States: `absent`, `partial`, `rules`, `checker`, `several`, `no verdict`,
`backend`, as the brief defines them.

## theory.md (30 rules)

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `theory.md#classes` | rules | `conversion/src/class.rs` `TypeClass`, `class_of` (the walk `ClassOf` over `walk.rs`); `Held::of`, `held`, `held_local` | The five classes as two answers (in the program, used once), each yes/no/maybe; how a binder holds its value under a mark. One place. | read |
| `theory.md#classes/counting` | rules | rules of typing log the position of each use (`count/src/log.rs`, the events); `count/src/replay/uses.rs` (`used`, `branch_ended`, `unused`, `whole_by_fields`) gives LUS4001 | One engine replays the log once; positions are written by the rule that asks the part. Faults said by `checker_report/src/usage.rs` (wording only). | searched |
| `theory.md#where-marks-are-written` | several | `conversion/src/class.rs` `TypeClass::refuses`, `changed_by` (LUS2018, LUS2057); `count/src/log.rs` `judge` (`Obligation::Fits`, `Unchanged` → `MarkInsideChangesClass`, `Belongs` → LUS2019 at each instance, `NotCounted` → LUS2057 in a ghost function); `typing/src/declarations.rs` `declared_class`, `stated_class_fits` (a `free type` with a field used once); `checker/src/expression.rs` `infer_other` / `holding_out_of_place` (a mark before what is no type, LUS2018); `checker/src/definition.rs:871`, `functions.rs:274`, `local.rs:303,674`, `expression.rs:884` (`constant` out of its place, LUS2018) | The verdict on a mark on a type is one table (`refuses`, `changed_by`) asked through obligations of the count. The checker alone decides that a mark before a value is out of place, and where `constant` may stand (five places, each a syntactic position). Those two do not overlap with the rules' question, so they cannot disagree on one program; the `constant` positions are a rule of `values.md` decided only in the checker. | read |
| `theory.md#where-marks-are-written/three-kinds-of-function` | rules | `conversion/src/class.rs` `kind_found` (kind of a type that states none), `kinds.rs` `kind_now`/`kind_read` (the one read of a kind); `count/src/log.rs` kind questions (`kind_judged`); `typing/src/binders.rs` (`Wrong::Kind` when a written kind is not the expected one, LUS2001); `count/src/replay/runs.rs` (`ErasedFunctionRuns`, LUS4002) | One computation of a kind; uses at run time judged by the replay. | read (`kind_found`, `kinds.rs`); searched (binders, runs) |
| `theory.md#rules` | several | rule 1: `count` positions (searched). Rule 4: `typing/src/proposition.rs` `proposition_holds` (LUS2047), `match_reads`/`motive_matters` (a `match`); `typing/src/forms.rs` `projection` (a field of a proof), the statement that takes a value apart (forms.rs:1515) and `gives_a_proof` (forms.rs:1639). Rule 5: `conversion/src/built.rs` (never built); `count/src/matching.rs` `fitting`; `count/src/replay/runs.rs` (LUS4003); the end of a path, see below. Rule 6: `typing/src/verdict.rs` (`mention_runs`, `callee_verdict`, `stated_action`), `count/src/action.rs` (`known`, reasons), `count/src/log.rs:2043,3006,3080` (LUS4021 where nothing runs, `CalledThroughNotKnown`, `CalledThroughMayNotEnd`), `typing/src/call.rs:863`; `checker_asking/src/actions.rs` `settle` (the least set of actions and the ranks, and LUS4021 for a lean that was an action); `rules/src/ends.rs` `block_stated` (checks what the checker stated); `checker/src/front.rs:142`, `loops.rs:675`, `writes.rs:663,671` (LUS4021 where nothing runs) | **Data out of a proof** is judged by three rules of typing, one per form (projection, binding by a pattern, `match`): each asks `is_proposition` of the field or the motive; the singleton condition (fields fixed by an index) is read only by `motive_matters`. Probe `theory-rules-4-singleton.lus` (a field fixed by an index, taken apart by a `match` and by a binding) is accepted both ways, so no disagreement was shown. **Where a path has ended** (rule 5, "a path that holds a value of a type with no constructor that can be built has ended") is decided by the count's replay (`count/src/replay.rs:912-923`, `Event::Unreached`, `JoinEnds`/`JoinCalled`, `EndBranches`) and again by the checker for meetings (`checker/src/meetings.rs` `ended_since`: `is_unreached` or `never_built_here` over the hypotheses; `checker/src/statements.rs` `contradiction_bound`). The count also ends a path at a call of a join point whose body never returned (`JoinCalled`); a probe (`syntax-match-a-path-that-has-ended.lus`) found the two agreeing on loops with no exit and on self-calling functions, so no disagreement was shown. Rule 5 on a `match` that runs nothing: probe `theory-rules-5-match-that-runs-nothing.lus`, a match on a `ghost` value whose branches run nothing is accepted, one whose branches spend a token is LUS4003. **Where nothing runs** for LUS4021 is read by the rules (`Standing`, the verdict) and by the checker as "no statement in front to bind into" (`in_front::take` is none); the two are separate reads of one question. | read (proposition.rs `match_reads`, forms.rs sites, actions.rs, meetings.rs `ended_since`, replay.rs 900-1110, front.rs, writes.rs, loops.rs); searched (verdict.rs, action.rs, log.rs) |
| `theory.md#what-a-type-is-made-of` | rules | `conversion/src/walk.rs` (one walk, `Property`), instances: `class.rs`, `built.rs`, `judgment.rs`, `layout.rs` | "Each property is read by one walk": the walk is one module, each property a `Property` of it. | searched |
| `theory.md#what-a-type-is-made-of/parts` | rules | `conversion/src/walk.rs` | as above | searched |
| `theory.md#what-a-type-is-made-of/leaves` | rules | `conversion/src/walk.rs` (`Property::leaf` in each property, e.g. `class.rs` `leaf`) |  | searched |
| `theory.md#what-a-type-is-made-of/cycles` | rules | `conversion/src/walk.rs`; `class.rs` (a mention at other arguments, `same_arguments`, the module comment); `built.rs` (least fixed point) | Class reads a cycle as least; the judgments as greatest (`judgment.rs`, not read). | searched |
| `theory.md#what-a-type-is-made-of/a-declared-former` | several | `checker_state/src/attributes.rs` (`#[polarity]`, `#[depth]` read and placed); `conversion/src/walk.rs` (enters an argument by its polarity); `conversion/src/judgment.rs` (a former's instance stands in place of the walk); the instance found by the checker's table (`checker_asking/src/instances.rs`) and stated to the rules | An instance of a judgment at a former is looked up in the checker's table; the rules check what the block states it read. The rule that "an instance at chosen arguments does not fit its attribute" is in the checker's reading of `#[instance]` (attributes.rs, LUS1015). | searched |
| `theory.md#the-class` | rules | `conversion/src/class.rs` (`ClassOf` and helpers; `array_class` for `Array`); count `Obligation::Belongs` (LUS2019); probe `theory-the-class-match-sort.lus`: a `match` given for a `free Type` binder whose branch is a token type is LUS2019 at the branch, as the text says | `array_class` reads `Array` by its table (`Known::Former { table: Array }`), a special case the text states (`memory.md#arrays`). | read |
| `theory.md#universes` | rules | `conversion/src/level.rs` (the facts a rule asks), `levels/src/facts.rs` (`Keeping`), `levels/src/check.rs` (`check_table`), `checker/src/definition.rs:627` (LUS2006 said at the site); probe `theory-universes-lowest.lus`: a type given for a `lowest ghost Type` binder is LUS2006, as written | One place for the facts and their check; the ranks are searched by whoever proposes (`levels/src/ranks.rs`) and checked. | searched |
| `theory.md#universes/blocks` | partial | `names/src/blocks.rs` (the grouping of statements into blocks, strongly connected parts); `cli/src/order.rs` (modules) | Blocks are made by the checker's grouping from the syntax; the rules take each block as given. The text says what a block is; only `names` decides it, one place, on the checker's side by the architecture's choice. **Missing**: "the levels that the type of a cell of static memory names are levels of the program, one at every mention, and the constraints of the whole program go up a level around no cycle": `levels/src/variance.rs` `places` reads the type of a `StaticCell` as `Irrelevant` (new levels at each mention), and no check over the whole program was found (search of `levels`, `rules`, `cli`). No probe could show it (writing a type into a static cell needs `main` and an access). Probe `theory-universes.lus`: the text's example `Z = Type; W: Z = Z;` passes, with `List(u64)` and `List(Type)` side by side. | read (variance.rs `places`); probe of the example |
| `theory.md#universes/variance` | rules | `levels/src/variance.rs` (`places`, `relation`, `under_mention`, `join`) |  | read (first 200 lines) |
| `theory.md#conversion-and-equality` | rules | `conversion/src/convert.rs` (conversion), `computation.rs` (unfolding), blame of `Wrong::Mismatch` → LUS2001 (`checker_report/src/blame.rs`) | `#[unfolds_only_when_closed]` stated by `checker/src/definition.rs` (`state_only_when_closed`) and read in conversion (not read). | searched |
| `theory.md#conversion-and-equality/eta` | rules | `conversion/src/convert.rs` (eta), `conversion/src/values_of.rs` (a quotient has none), `convert.rs` `unless_one_value` (one value) | Probe `theory-conversion-and-equality-eta.lus`: two `Unit`, two values of a record of no field, two functions into `Unit`, a record and its constructor over its projections, and `f` and `function (n) { f(n = n) }` are each one by `.Reflexivity`. | searched; probe |
| `theory.md#conversion-and-equality/propositions` | rules | `conversion/src/convert.rs` (proof irrelevance by the class bit of a neutral, architecture "Propositions and equality") |  | searched |
| `theory.md#conversion-and-equality/lemmas` | rules | `conversion/src/convert.rs` / evaluation: a lemma does not unfold |  | searched |
| `theory.md#conversion-and-equality/tokens` | rules | `conversion/src/convert.rs` (a declared former with `OneValue` read as one value, `one_value`) |  | searched |
| `theory.md#conversion-and-equality/declared-formers` | several | `conversion/src/convert.rs` (two applications by their arguments); `conversion/src/unify.rs` (the unification of a `match` leaves their equation); `checker_asking/src/unify.rs` (solving an unknown argument from the other side) | Three readers of "a declared former is not injective". Conversion compares arguments (equal where arguments are); unification of indices must not take two apart; the checker's solver solves an argument from the other side (a guess, checked by conversion). Not shown to disagree. | searched |
| `theory.md#conversion-and-equality/equality` | rules | `conversion/src/equality.rs` `row`, `row_of_view` (the view row), `floats.rs` (floats) | Every row of the table has code by the module comment; `row_of_view` read. | searched (row_of_view read) |
| `theory.md#conversion-and-equality/two-applications-of-one-type` | rules | `conversion/src/equality.rs` (`Part::Index`, `Part::Related`) | "their least equivalences are compared, not the relations as written": the comment says the row holds the equality of the two equalities of classes; not probed. | searched |
| `theory.md#conversion-and-equality/quotients` | rules | `conversion/src/values_of.rs` `values_of` (the one answer, `DECIDERS`), `typing/src/matching.rs:1505` and `forms.rs:2598` (`QuotientRead`, LUS2060) | The structure test lists one answerer of "how two values of a `type` are one". | searched |
| `theory.md#conversion-and-equality/cast` | several | `conversion/src/cast.rs` (how a cast computes); `typing/src/equality.rs` (rule of `cast`); `checker/src/casts.rs` (a `match` on a proof written as a cast); `checker_tokens/src/checked.rs` `checked` (the cast the checker writes where a part does not fit, "the one place they meet"); `checker_tokens/src/proof_casts.rs` | The checker decides where a cast is written (a proposer); the rules type it and compute it. That is the architecture's division (propose, decide). | searched |
| `theory.md#conversion-and-equality/ap` | rules | `typing/src/equality.rs` (rule of `ap`) |  | searched |
| `theory.md#conversion-and-equality/cast-reflexivity` | rules | `conversion/src/cast.rs` |  | searched |
| `theory.md#conversion-and-equality/indexed-types` | rules | `conversion/src/cast.rs` (a cast between applications of an indexed type), `typing/src/matching.rs` (the K rule: a `match` on a type of one constructor that is a proof or has no field) |  | searched |
| `theory.md#conversion-and-equality/arithmetic` | rules | `conversion/src/arithmetic.rs` (linear forms), `conversion/src/reading.rs` (`linear_one`, `linear_operation`: the operations read, the difference of `Natural` with its proof among them), `known.rs` (the roles of the system), `rules/src/known.rs` (the laws checked) | Probe `theory-conversion-and-equality-arithmetic.lus`: `Array(u64, a + b)` and `Array(u64, b + a)`, `2 * a` and `a + a`, `.Successor(m)` and `m + 1`, `.Negative(0)` and `-1` are equal by `.Reflexivity`. `a * b` and `b * a` are accepted too, but through the cast the checker writes where a decider shows two sides equal, not by conversion: a probe cannot tell conversion from that cast. | searched; probe |
| `theory.md#conversion-and-equality/rules-of-computation` | several | `writer/src/rule_stands.rs` `rule_stands` (ends, critical pairs, joins, condition is a proposition; LUS2051 reasons); `checker/src/definition.rs:330-400` (the precedence of definitions by module height and place, handed to `rule_stands` as a closure, and **"a rule is stated in the file of the head of its left side"**, decided here alone: `Ok(_) =>` LUS2051); `conversion/src/computation.rs` (reading a stuck call by a rule); `work/src/rules_in_force.rs` (the trees, `named`) | `rule_stands` is asked by the checker after the block is admitted and is no judgment of `block_ends`: a proposer that did not ask it would admit a rule unchecked. The home-file condition and the order between modules are written in the checker. | read (definition.rs 330-400, rule_stands.rs comment); searched (body) |
| `theory.md#conversion-and-equality/rules-of-a-goal` | several | `work/src/rules_in_force.rs:281` (`Known::Gives`, the goal and no right side); `writer/src/rule_stands.rs` (`OfJudgment`, conditions erased); `rules/src/known.rs:536` (`is_gives`); `checker_search/src/conditional.rs` (the driver of goals reads them); the home-file condition in `checker/src/definition.rs` as above |  | searched |

## syntax.md (91 rules)

A state `parser` is added for this file: the rule is decided by the
parser (`syntax/src/parser.rs`, `lexer`), which is neither a crate of
the rules nor one of the six of the checker. The names, the paths and
the modules are decided in `names`, `checker_state` and `cli`, which
`compiler/architecture.md` (Modules) puts on the checker's side on
purpose: "Names, paths and visibility are the checker's, and the rules
check nothing of them". Those rows say `checker`, by design.

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `syntax.md#grammar` | parser | `syntax/src/parser.rs`; probe `syntax-grammar.lus`: chained comparisons, `-` then space then digits, and `=>` are each LUS0001 |  | searched (probe) |
| `syntax.md#grammar/where-a-statement-stands` | several | `syntax/src/parser.rs` (LUS0005 at the top level and in a block); `checker/src/definition.rs` (a tuple pattern at the top level on what is no module); `checker_tokens/src/in_front.rs` | Statement positions in the parser; "a tuple pattern whose value is no module is LUS0005" can only be decided once the value is resolved, in the checker. Not overlapping. | searched |
| `syntax.md#grammar/parentheses` | parser | `syntax/src/parser.rs` |  | searched |
| `syntax.md#grammar/a-result` | parser | `syntax/src/parser.rs` |  | searched |
| `syntax.md#grammar/function` | parser | `syntax/src/parser.rs` |  | searched |
| `syntax.md#grammar/a-part` | parser | `syntax/src/parser.rs` (a part is two numbers and `/`); typing of a part in `checker/src/literals.rs` |  | searched |
| `syntax.md#grammar/tokens` | parser | `syntax/src/token.rs`, `lexer`; probe `syntax-grammar-tokens.lus`: `y -1` is read as `y - 1` (LUS3001 for the difference), `lowest = 3;` reads `lowest` as a name | `lowest = 3;` at the top level is LUS2002 "no integer type is the default"; the text says a top-level definition of class `free` is computed "with its type written" (`#definitions/the-top-level`), so that is by the text. | searched (probe) |
| `syntax.md#definitions` | checker | `checker/src/definition.rs:694` (LUS1006), `:722,1168,1344` (LUS1007), `names/src/blocks.rs` (a forward declaration and its definition are one), `self`/`Self`/labels in `checker_state/src/resolve.rs` | Names, by design. | searched |
| `syntax.md#definitions/attributes` | partial | `checker_state/src/attributes.rs` `read`, `placed` (LUS1014, LUS1015, LUS1007 for one written twice); `checker_state/src/roles.rs:180,209`; `checker/src/definition.rs:1296,1852`; `checker/src/logs_declared.rs` (`log`), `checker/src/definition.rs:806` (LUS9004 "`log` before a forward declaration") | **partial**: `budget(n)` is read and placed but no stage reads it (architecture.md, Limits: "The attribute `budget(n)` that raises them is read by no stage yet"); `#[log]` before a forward declaration is LUS9004, not built: probe `syntax-definitions-attributes.lus`, which also shows a second error resting on the first (LUS1007 at the definition, since the failed declaration is not read as one; see `errors.md#what-a-run-reports`). The attribute is data the checker hands the rules: `polarity`, `depth`, `role`, `instance` are stated to the block and the rules check what they read (searched). | searched |
| `syntax.md#definitions/declarations` | parser | `syntax/src/parser.rs` (the symbol string, LUS0001 on a zero byte), `cli/src/check.rs` `symbols_agree` (LUS6006, compilation.md) | The paragraph *declared-functions* (no rule of its own) is here too: no verdict; Restates `theory.md#where-marks-are-written/three-kinds-of-function` and `compilation.md#declared-functions`. | searched |
| `syntax.md#definitions/declared-types` | rules | `typing/src/declarations.rs:101` (`BareType`, LUS2017) |  | read |
| `syntax.md#definitions/declared-values` | rules | `typing/src/declarations.rs:131` (`DeclaredValueNothingGives`, LUS2031); a declared function to `Empty` that never returns: `count/src/replay.rs` (`built` Never ends the path) |  | searched |
| `syntax.md#definitions/the-top-level` | several | `typing/src/declarations.rs` `declared_class` (LUS2031 for a top-level name of class `linear` or `tracked`); computed as `constant`: `rules/src/constant.rs`? (not found under `rules`; `count/src/constant.rs`, `replay/closed.rs`); `checker/src/front.rs:142` (LUS4021 "nothing runs at the top level", decided by there being no statement in front) | "Nothing runs at the top level" is read by the rules (standing) and by the checker (no front), as in `theory.md#rules`. | searched |
| `syntax.md#application/the-callee` | checker | `checker/src/call.rs` `Callee::{Counted, Erased}` chosen by the walk (`checker/src/expression.rs`, `functions.rs`, `constructors.rs`) from the class at the declaration (`conversion/src/class.rs` `declared_erased`) | Which entries need names is a rule of the source, so it is the checker's; the class it reads is the rules'. | searched |
| `syntax.md#application/written-and-implicit` | no verdict |  | Defines written and implicit. | read |
| `syntax.md#application/one-order` | checker | `checker/src/call.rs` `read_entries` (LUS2058 `out_of_order` with its fix, LUS2055, LUS2008 "more entries by place") | One place for every callee, a pattern included (the module comment and the code agree). | read (call.rs 1-230) |
| `syntax.md#application/names-at-a-callee-that-runs` | checker | `checker/src/call.rs:266` (LUS2059 and its fix), `:183` (LUS2009) |  | read (part) |
| `syntax.md#application/_-at-a-call` | checker | `checker/src/call.rs` (a `_` entry is an unknown); `checker_tokens/src/called.rs` (a `_` at a token is a request) |  | searched |
| `syntax.md#application/what-is-left-out` | partial | `checker_tokens/src/called.rs` `left_out` (LUS2008 "`x` runs, and no entry gives it", decided by `held` at the time of the call); `checker_tokens/src/stages.rs` `stages` (the order of stages; LUS2008/LUS2021 for an unknown still open that runs, `stages.rs:944-958`); `checker_asking/src/unify.rs` | **"A binder that runs is never found"** is decided only by the checker, and only where the class of the binder is known when the call is walked. Probe `syntax-application-what-is-left-out.lus`: `f = function (T: free Type = _, x: T) -> (r: u64, s: Same(T, x))`; `f(T = u64)` is LUS2008, but `f()` at an expected type that fixes `T` and `x` is **accepted**: `x`, which runs, was found by unification. The verdict depends on when the class became known. No rule checks that a binder that runs was given. | read; probe |
| `syntax.md#application/a-proposition-left-out` | checker | `checker_tokens/src/stages.rs` (the stage of hypotheses), `checker_asking/src/unify.rs` `hypotheses_in_scope`, `checker_tokens/src/facts.rs` (a fact) | A proposer's search; the rules check the value given against the binder's type. Which hypothesis is "innermost" is the checker's alone, and any proof is the same, so this is a search and not a verdict. | searched |
| `syntax.md#application/defaults` | several | `checker/src/loops.rs:1700` (LUS2022 on an invariant); `count/src/log.rs:3416` (`Obligation::Defaulted` → `DefaultWhereItRuns`, LUS2022); `conversion/src/class.rs` `defaults_no_call_finds` (LUS2053) and `checker/src/functions.rs:665` (says it); the default put in last by `checker_tokens/src/stages.rs` | LUS2022 has two deciders: the rules' obligation for a binder, and the checker for an invariant of a loop. Different forms; not shown to disagree. | searched |
| `syntax.md#application/keys` | no verdict |  | Restates `values.md#constants-and-keys`. | read |
| `syntax.md#application/_-in-a-signature` | checker | `checker/src/signatures.rs` (a `_` argument in a binder type is a new binder); LUS2002 for `-> Frozen(at, _)` |  | searched |
| `syntax.md#application/a-written-log-where-one-is-found` | checker | `checker_asking/src/log_entries.rs` (the wrap in a lambda, LUS2001 at `:433`) |  | searched |
| `syntax.md#application/some-value-of-a-type` | checker | `checker/src/some.rs` `formed`, `packs`, `packed`, `of_cell` | Packing is written by the checker and typed by the rules (a tuple type). | searched |
| `syntax.md#application/lambdas` | checker | `checker/src/functions.rs` (`lambda`, LUS2008 at `:518` where a written binder is not listed); waiting on an unknown: `checker/src/steps.rs` |  | searched |
| `syntax.md#application/constructors` | partial | `checker_tokens/src/called.rs:578` (LUS2024), `checker/src/expression.rs:429,1374`, `checker/src/ends.rs:202`, `checker_tokens/src/called.rs:479` (LUS2025, four places) | LUS2025 "a constructor with nothing to give its type" is said in four places of the checker, each for one way the type is missing (at once, at the end of the definition, through a call written). **partial**: a step after a constructor written with no type, `.Some(value = 1).value`, is LUS9004 "what follows this constructor" (`checker/src/expression.rs:1108`) where the text says LUS2025: probe `syntax-application-constructors.lus`. With its type, `Pair.(first = 1, second = 2).second`, it is accepted. | searched |
| `syntax.md#application/a-constructor-with-its-type` | checker | `checker/src/constructors.rs` | A step after a constructor with its type is accepted (probe `syntax-application-constructors.lus`). | searched |
| `syntax.md#application/holes` | several | `checker_asking/src/unify.rs:2264` `hole_runs` and `checker_tokens/src/stages.rs:958` (LUS2021, two places); `checker/src/ends.rs:224-235`, `checker_asking/src/unify.rs:2230` (LUS2002) | LUS2021 is said in two places of the checker (`checker_asking/src/unify.rs` `hole_runs`, `checker_tokens/src/stages.rs:958`). Probe `syntax-application-holes.lus`: a hole in a runtime position is LUS2021 even where unification fixes it ("write `5` here"), as the text says. The left-out binder of `#application/what-is-left-out` is the same question and is not asked once unification has fixed it: the two places differ in what they cover. | read; probe |
| `syntax.md#inductive-types` | partial | `checker/src/definition.rs` `type_definition`, `type_over` (LUS9004 at `:2411` "this field"); `checker/src/expression.rs:1527` (LUS9004 "this after `Self`"); rules of a declaration `rules/src/declaring.rs`, `typing/src/declarations.rs` (`stands_at_declared`, a former at its declared type) | **partial**: a `type` given a declared type is built (`tests/inductive/declared_types.lus`, `declared_type_errors.lus`). Two other sites, a field that is no binder (`definition.rs:2383`) and a step after `Self(...)` (`expression.rs:1527`), are fallbacks whose programs were not found. | searched |
| `syntax.md#inductive-types/a-records-constructor-with-no-name` | parser | `syntax/src/parser.rs` (LUS0001 beside another constructor) |  | searched |
| `syntax.md#inductive-types/a-type-inside-another-value` | checker | `checker/src/local.rs` `unbound_type`; shape key `checker/src/definition.rs` `shape_key_of`; `terms` `freeze_group`; `rules` `Admissions::admit_shape`; probe `syntax-inductive-types-a-type-inside-another-value.lus`: two such types alike are one, a label changes nothing, a field named otherwise is LUS2001, `public` before a constructor is LUS0005 | The message of the mismatch prints both types as `_` (printer). | searched (probe) |
| `syntax.md#inductive-types/parameters-and-indices` | checker | `checker/src/definition.rs` (which binders are parameters; LUS2008 at `:2398` "the type has an index, so each constructor writes its result type") | Which binders are parameters is decided by the checker from the constructors' results; the rules read what the block states. The paragraph *the-class-of-a-type* (no rule of its own) is here too: rules; `conversion/src/class.rs`; `typing/src/declarations.rs` `stated_class_fits` (LUS2018 for a `free type` with a field used once) | read (`typing/src/declarations.rs` `constructor`, `is_former_at`) |
| `syntax.md#inductive-types/taking-a-value-apart` | rules | `conversion/src/class.rs` `Held::holds` (the table, read) |  | read |
| `syntax.md#inductive-types/parameters-left-out` | checker | `checker/src/definition.rs:2369` (LUS2037) |  | searched |
| `syntax.md#inductive-types/positivity` | rules | `rules/src/positive.rs` `positive`, `strictly*` (said by `checker/src/definition.rs:2612`); probe `syntax-inductive-types-positivity.lus`: `Self` in a `positive` argument of a declared former and in an index of a constructor's result are LUS5004; in `unused` and `contained` arguments accepted | The paragraph *under-a-match-that-does-not-reduce* (no rule of its own) is here too: rules; `rules/src/positive.rs` `strictly_waiting`, `strictly_branches`. A `match` on an address holds nothing being defined in its branches (`in_cell`); the hypotheses of a branch are read through the types the scrutinee reads (`tests/inductive/self_under_a_match_on_an_address.lus`, `self_in_the_hypotheses_of_a_branch.lus`) | searched (probe) |
| `syntax.md#inductive-types/through-a-definition-that-calls-itself` | rules | `rules/src/positive.rs` `strictly_called` (a call opened from its head, whatever its arguments), `strictly_inside` (a call inside its own opening, whatever stands over it), `positive_parameters`, `body_at_variables`, `body_stands`; a local function that calls itself is its join point (`Itself::Join`), read in the scope it was made in | `tests/inductive/through_a_local_function.lus`, `through_a_call_of_itself.lus`, `parameters_used_positively.lus` | searched (probe) |
| `syntax.md#functions` | checker | `checker/src/functions.rs`; LUS9004 at `checker/src/signatures.rs:185` "this binder" | LUS9004 at `signatures.rs:182` is the fallback for `...` in the binders of a function with a body, which the parser already refuses (LUS0001); `...` in the type of an `external` is read elsewhere (`tests/externals/variadic.lus`). | searched |
| `syntax.md#functions/the-result` | several | `checker/src/signatures.rs:165` (LUS2036 for a bare entry that names no parameter); a tuple result of class `tracked` found at each exit: `checker_tokens/src/stages.rs`; LUS4001 for a token not named: the count | The paragraph *a-function-with-no-value* (no rule of its own) is here too: rules; `typing/src/binders.rs` (a function type with no `->` runs and gives `Unit`); LUS2027 `checker/src/statements.rs:300` | searched |
| `syntax.md#functions/lambdas` | several | `count/src/replay/uses.rs:390` (`Captured`, LUS4004); `checker/src/functions.rs` (the wait for a tracked binder type, a pattern that may not fit is LUS2014) | LUS4004 decided by the replay alone (`Captured`). | searched |
| `syntax.md#functions/a-lambdas-environment` | checker | `checker/src/environment.rs` (the type of `Kept` solved to the tuple of tokens, `kept` built field by field); `Check::made_outside_lambda` (the rules' count says which locals a lambda would capture) | A proposer's construction; the rules type the result. | searched |
| `syntax.md#functions/what-no-lambda-captures` | rules | `count/src/replay/captured.rs` (LUS4028, `CaptureOfFactNotObjective`), judged by `Objective`/`Capturable` |  | searched |
| `syntax.md#functions/capture-by-the-result` | rules | `count/src/replay/captured.rs` |  | searched |
| `syntax.md#functions/self-in-a-lambda` | checker | `checker_state/src/resolve.rs` (what `self` names) | Names, by design. | searched |
| `syntax.md#match` | several | `typing/src/matching.rs` (the rule of a `match`: `Wrong::MissingBranch`, `BranchCount`, `NotAnInductive`); `checker/src/rows.rs:581` (LUS2013), `:905,2032` (LUS2014 with the value no row takes, written as a pattern) | Coverage is answered by the rules (a constructor that fits with no branch is the step's refusal) and by the checker's tree of rows, which says LUS2014 first. The rows ask the rules' unification (`typing/src/search.rs` `probe`), so the question "does this constructor fit" has one answerer; "is it covered" is read twice. | searched |
| `syntax.md#match/unification` | rules | `conversion/src/unify.rs` (the rules in order); `typing/src/search.rs` `probe` (the same unification for a proposer) | One list of rules. | searched |
| `syntax.md#match/a-branch-that-contradicts` | several | `checker/src/statements.rs` `contradiction_bound`; `checker_search/src/deciders.rs` `contradicted`; `checker/src/meetings.rs` (`End::Refuted`) | A block with no value is the value of any type where the hypotheses contradict: decided by a decider of the checker and written as a proof the rules check. | searched |
| `syntax.md#match/the-motive` | checker | `checker_tokens/src/motives.rs` (the motive read off the type expected); `checker/src/ends.rs`/`rows.rs:2346,2366` (LUS2002) |  | searched |
| `syntax.md#match/refinement` | rules | `typing/src/matching.rs` (the refinement in force for the step that asks a branch; architecture "A match") |  | searched |
| `syntax.md#match/a-known-value` | rules | `typing/src/matching.rs` |  | searched |
| `syntax.md#match/the-hypotheses-of-a-branch` | rules | `typing/src/matching.rs` `bound_equations`; `typing/src/search.rs` `Probe::hypotheses` |  | searched |
| `syntax.md#match/usage` | rules | `count/src/replay/uses.rs` (a `match` is one use; branches agree, `branch_ended`) |  | read (uses.rs comment and fn list) |
| `syntax.md#match/a-path-that-has-ended` | several | `count/src/replay.rs:912-923,1075-1106` (`never_returns`); `checker/src/meetings.rs` `ended_since`, `End::Ended`; `checker/src/statements.rs` `contradiction_bound` | Two readers of "this path has ended": the count's replay and `meetings.rs` `ended_since`. The disagreement claimed from reading was **not shown**: probe `syntax-match-a-path-that-has-ended.lus`. A loop with no exit at a branch end is accepted by both, alone and at a meeting; a function written in a body that calls itself and never returns, at a branch end, is refused by both (LUS4023 at the meeting, LUS4001 by the count alone), which is what the text says (only a value of a type never built, or a loop with no exit, ends a path). The count's `JoinCalled` is reached by loops, which the meeting also reads as ended. | read; probe |
| `syntax.md#match/a-match-on-an-address` | several | `typing/src/tags.rs` (`Primitive::Tag`, the read of the tag); `checker/src/tags.rs`; LUS2013 for an unnamed value in the cell (`Wrong::UnnamedInCell`); a look: `count/src/looks.rs` | Rules and checker each per the architecture (the checker writes the read through the access or the shell; the rules type it). | searched |
| `syntax.md#match/tokens` | checker | `checker/src/meetings.rs` (the meeting of the branches) | See `#where-paths-meet`. | searched |
| `syntax.md#match/patterns` | checker | `checker/src/call.rs` (entries of a pattern), `checker/src/rows.rs` (LUS1007 a name bound twice: `checker_tokens/src/in_front.rs:730`?) |  | searched |
| `syntax.md#match/rows` | checker | `checker/src/rows.rs` (the tree, LUS2056 at `:2447,2471`, LUS2014) | The core sees one level; the rows are the checker's by the architecture. | searched |
| `syntax.md#match/a-match-on-a-quotient` | rules | `typing/src/matching.rs:1505`, `typing/src/forms.rs:2598` (`QuotientRead`, LUS2060), `typing/src/proposition.rs` `match_reads` (the proof owed) |  | searched |
| `syntax.md#match/as` | checker | `checker/src/rows.rs` (a name for the whole value) |  | searched |
| `syntax.md#blocks` | several | `checker/src/statements.rs:300` and `checker/src/paths.rs:454` `broken` (LUS2027, two places sharing `takes_its_type`); `checker_tokens/src/called.rs` `no_value` (LUS2012, from the build of the value with every entry left out); LUS9004 at `checker/src/statements.rs:669` "this statement in a block"; the rule of a sequence `typing/src/forms.rs` | Whether a block has a value is decided by the checker; the rules type what it writes. LUS9004 at `statements.rs:669` is the fallback for a statement of the top level in a block, which the parser refuses first (LUS0005). | searched |
| `syntax.md#blocks/writes` | several | `checker/src/writes.rs` (rebinding; LUS2040 at `:990`); `count/src/log.rs:2231` `may_write` (`ErasedWriteToOuter`, LUS4030, said at `checker/src/writes.rs:868`) | LUS4030 one rule; LUS2040 decided by the checker alone (a name). | read (writes.rs 855-880, log.rs `may_write` call) |
| `syntax.md#blocks/bindings` | rules | `typing/src/forms.rs` (the sequence: a binding of a call that is no term is a new value), the count (a binding counts at the class of the binder); `checker/src/front.rs` (bound in front) | The paragraph *a-call-that-is-no-term* (no rule of its own) is here too: several; `checker/src/front.rs`, `checker_tokens/src/in_front.rs` (bound in front), the verdict `typing/src/verdict.rs`; Where the call is bound is the checker's; whether it is a term is the rules'. | searched |
| `syntax.md#blocks/patterns-in-a-binding` | rules | `typing/src/matching.rs` (a statement that takes a value apart is the rule of a `match`); LUS2014 from `checker/src/rows.rs` |  | searched |
| `syntax.md#where-paths-meet` | checker | `checker/src/meetings.rs` (one module: the first end that falls through fixes the tokens, the others are searched, parts that differ opened); LUS4023 at four places of `meetings.rs` | A proposer's decision by the architecture ("Where paths meet"), its result typed by the rules as each end gives its value. Whether two paths' tokens "keep as much" is decided here alone. | searched |
| `syntax.md#where-paths-meet/tokens-leave` | checker | `checker/src/meetings.rs` |  | searched |
| `syntax.md#where-paths-meet/each-path-is-asked` | checker | `checker/src/meetings.rs`; the search `checker_tokens/src/lib.rs` |  | searched |
| `syntax.md#where-paths-meet/parts-that-differ` | checker | `checker/src/meetings.rs`, `checker_asking/src/unify.rs` `converts_with_parts_open` |  | searched |
| `syntax.md#where-paths-meet/cycles` | checker | `checker_asking/src/heads.rs` `where_it_stands`, `checker/src/loop_heads.rs` |  | searched |
| `syntax.md#where-paths-meet/what-only-a-path-has` | checker | `checker/src/meetings.rs` (LUS4023 "give it in the value") |  | searched |
| `syntax.md#where-paths-meet/logs` | checker | `checker_asking/src/log_entries.rs` (taking `t` off, LUS2001 at `:433`); the laws read from the monoid |  | searched |
| `syntax.md#where-paths-meet/the-trace` | checker | `checker_asking/src/log_entries.rs` |  | searched |
| `syntax.md#where-paths-meet/the-end-of-a-path` | rules | `checker/src/paths.rs` `closed` (one function for every end, the architecture's); the close it does is rules' (`Check::statement_ends`); LUS4001 for a value with nowhere to go: the count | One function by construction ("a way out that closes nothing cannot be written"). | searched |
| `syntax.md#termination` | rules | `typing/src/termination.rs` (`goes_down`, pieces), `rules/src/termination.rs` `stated_termination` (checks the stated lists where the block ends); the lists found by `checker_state/src/termination.rs` | The checker searches the lists; the rules check them. | read (module comments, `stated_termination` doc) |
| `syntax.md#termination/structural` | several | `typing/src/termination.rs` (a piece, a call smaller); `checker_state/src/termination.rs` (`lists`, LUS5001 at `:237` "mentioned inside its own cycle and not called", LUS5001 at `:341`); `rules/src/termination.rs` (`Wrong::Recursion` for the same mention) | "A name of its own cycle is no value" is said by the checker from the log and checked again by the rules; a disagreement would be LUS7001, never an accepted program. | read (checker_state termination.rs 225-300) |
| `syntax.md#termination/a-measure` | several | `checker/src/measure.rs` (the measure inferred, LUS5005 at `:729,1289`); `checker/src/loops.rs:861` (LUS5005 for a loop) | The measure is a proposer's: the definitions with a fuel are ordinary members the rules check. LUS5005 is said in three places of the checker. | searched |
| `syntax.md#termination/when-a-definition-unfolds` | rules | `terms` (the clock), `Check::close_cycle`, unfolding in `conversion/src/computation.rs`/`convert.rs` | Not read: the rule that a call does not unfold where the argument at a list parameter is a projection or an application of a variable. | searched |
| `syntax.md#termination/fuel` | rules | `typing/src/termination.rs` (a piece of function type applied); `rules/src/known.rs` (`Accessible` role) |  | searched |
| `syntax.md#termination/may-not-end` | several | `typing/src/holds.rs` (what may not end, through records), `values/src/holds.rs`; `checker_state/src/termination.rs:288` (LUS5003 when the part closes, `holds_of_part`); `rules/src/termination.rs` (`Wrong::MayNotEnd`); `typing/src/join.rs:346-390` (an `unbounded` loop carries `Obligations(_, .Nil)`) | Like LUS5001: said by the checker, checked again by the rules. | searched |
| `syntax.md#termination/in-a-record` | rules | `typing/src/holds.rs` |  | searched |
| `syntax.md#modules-and-visibility` | checker | `checker_state/src/checker.rs:1024`, `resolve.rs:243` (LUS1005); `checker/src/records.rs:127,272`, `expression.rs:1860`, `checker_tokens/src/lib.rs:1061` (LUS4022, four places) | LUS4022 "a value that holds tokens is opened outside its module" is decided in four places of the checker, by design (architecture.md, Modules: it "rests on the checker"). No rule behind it. Read: three use `checker_asking/src/unify.rs` `private_constructor` (any constructor not `public`, of a type whose block has a home module); `checker/src/expression.rs:1825-1845` writes the same predicate again inline instead of calling it. `CheckerState::may_write` (LUS1005) asks of one constructor whether it is `public`. So the visibility of a constructor has two predicates: one per constructor for building, one for the whole type for opening. | read (the four LUS4022 sites, `private_constructor`, `may_write`) |
| `syntax.md#modules-and-visibility/roots-and-paths` | checker | `cli/src/sources.rs` (LUS1002, LUS1013), `names/src/names.rs` |  | searched |
| `syntax.md#modules-and-visibility/a-module-is-a-value` | checker | `checker_state/src/resolve.rs:121,173`, `checker/src/expression.rs:1326,1331` (LUS1010, four places) |  | searched |
| `syntax.md#modules-and-visibility/a-pattern-on-a-module` | checker | `checker/src/definition.rs` (a pattern on a module), LUS2011 and LUS1005 |  | searched |
| `syntax.md#modules-and-visibility/the-graph` | checker | `cli/src/order.rs` (LUS1003), `cli/src/sources.rs` |  | searched |
| `syntax.md#modules-and-visibility/seeing-and-naming` | checker | `checker_state/src/resolve.rs`, `names/src/names.rs` `Module::field` |  | searched |
| `syntax.md#tuple-types` | rules | `typing/src/binders.rs` (a tuple type), `checker/src/tuples.rs` |  | searched |
| `syntax.md#tuple-types/fields` | rules | `typing/src/binders.rs` |  | searched |
| `syntax.md#tuple-types/class` | rules | `conversion/src/class.rs` (joins the fields, each under its mark) | The paragraph *values-and-patterns* (no rule of its own) is here too: checker; `checker/src/call.rs` (the entries), `checker/src/tuples.rs` The paragraph *a-default* (no rule of its own) is here too: no verdict; Restates `#application/defaults`. The paragraph *equality-is-structural* (no rule of its own) is here too: rules; `conversion/src/convert.rs` (two tuple types binder for binder, `marks_one`) | read |
| `syntax.md#tuple-types/not-a-resource` | no verdict |  | Says what a resource is; the rule is `tokens.md#private-constructors`. | read |
| `syntax.md#tuple-types/one-field` | parser | `syntax/src/parser.rs` (`()` does not exist) |  | searched |
| `syntax.md#tuple-types/one-entry` | several | `checker/src/call.rs` (`One::FieldOnly`, LUS2011); `checker/src/expression.rs:647` (LUS2023), `:201` and `signatures.rs:165` (LUS2036); a tuple with no type to take, `checker/src/tuples.rs:129` (LUS2002) |  | searched |

## values.md (46 rules)

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `values.md#literals` | checker | `checker/src/literals.rs` (a literal typed by the type expected; the literal waits on an unknown type; LUS2002 at `:228,238`) |  | searched |
| `values.md#literals/numbers` | several | `typing/src/numbers.rs` `number_fits`, `literal_fits` (a closed integer type, LUS2015 as `Wrong::DoesNotFit`); `checker_search/src/deciders.rs:2055-2100` (a type whose sign or width is a key: the hole decided by cases, and "no integer type holds a number of more than 64 bits", `fits_a_word`, LUS2015 said here three times); `checker/src/literals.rs:258` | The fit is decided by the rules where the type is closed and by a decided hole (checked by the rules' certificate) where it is keyed; the "more than 64 bits" verdict at a keyed type is the checker's own. | read (numbers.rs 100-150, deciders.rs 2055-2100) |
| `values.md#literals/integers` | rules | `conversion/src/equation.rs` (a declared function of `fixed_integers.lus` computes on literals by the equation of its result); keys from an operand's type in `checker/src/operators.rs` |  | searched |
| `values.md#literals/floats` | rules | `values/src/floats.rs`, `conversion/src/floats.rs`, `checker/src/literals.rs` (nearest float, ties to even) |  | searched |
| `values.md#literals/parts-and-rationals` | several | `typing/src/numbers.rs` `literal_fits` (LUS2039); `checker/src/literals.rs`, `checker/src/operators.rs` (a part written as a fraction) |  | searched |
| `values.md#literals/strings` | checker | `checker/src/literals.rs` (a `Pointer(Text)`, `text_address`, `text_frozen` roles) |  | searched |
| `values.md#literals/lists-and-arrays` | several | `checker/src/literals.rs`, `checker/src/arrays.rs` (`[e; n]`: a list, an array or a vector by the type expected); LUS4001 for a `linear` `e` used `n` times: the count |  | searched |
| `values.md#literals/natural` | rules | `conversion/src/arithmetic.rs`, `conversion/src/reading.rs` (offsets peeled at both orders) | "These are rules of reduction": an order with closed offsets on both sides is read in one step. Not read. Probe `values-literals-natural.lus`: `3 + x <= 5 + y` read as `x <= 2 + y`, `5 + x <= 3 + y` as `2 + x <= y`, and `<` as `<=` with one more, each given as the proof of the other. | searched; probe |
| `values.md#literals/integer` | rules | `rules/src/known.rs` (the role `Integer`), `conversion/src/arithmetic.rs` |  | searched |
| `values.md#operators` | checker | `checker/src/operators.rs` (an operator is a role, by one table; the call written as any call); the instance from `checker_asking/src/instances.rs` |  | searched |
| `values.md#operators/at-which-type` | checker | `checker/src/operators.rs` `operation` and the meet of operands | A proposer's reading; the rules type the call it writes. | searched |
| `values.md#operators/where-an-operator-stands` | checker | `checker_asking/src/instances.rs:357` (the verdict: an operator at a type that is no number, where code runs, with the fix `instance.field(a, b)`); `checker/src/operators.rs:596`, `cells.rs:381`, `places.rs:836`, `records.rs:370` (also LUS2016, but each for "no statement stands here to bind it in front") | The verdict of the rule is one place, in the checker alone. The four other LUS2016 sites answer another question, whether a statement stands to bind a call in front, which `front.rs`, `loops.rs` and `writes.rs` answer with LUS4021: one question, two codes (see the summary, concept 1). | read |
| `values.md#operators/what-it-owes` | rules | the hole of the operation: `checker_search/src/decided.rs` (search), `work/src/certificate.rs` (check) |  | searched |
| `values.md#operators/floats` | checker | `checker/src/operators.rs`; the instances of `floats.lus` |  | searched |
| `values.md#operators/addresses` | checker | `checker/src/operators.rs` (`decide_address_equal`, `decide_address_not_equal` roles) |  | searched |
| `values.md#operators/propositions` | checker | `checker/src/operators.rs` (`related`: `Less`, `LessOrEqual`, `Equal`, `Not(Equal)`, the float orders, the addresses); probe `values-operators-propositions.lus`: `n != m` and `n == m` of two `Natural`s in a ghost function, at `Decision(n != m)`, accepted |  | searched (probe) |
| `values.md#operators/propositions-over-numbers` | partial | `checker/src/operators.rs` (`number_meet`, `Domain`); LUS9004 at `operators.rs:973` "`!=` deciding two numbers" where `related` gives no relation at a domain of numbers | One case of a comparison of numbers is not built (LUS9004); which program reaches it was not found (the probe above did not). | read (operators.rs 900-985) |
| `values.md#operators/deciding-a-proposition` | checker | `checker/src/decide.rs` (`decide(P)`, LUS2001 at `:42`); `Not(Not(Q))` read as `Q` in scope: not located |  | searched |
| `values.md#operators/numbers` | checker | `checker/src/operators.rs`; `natural`/`integer` of a word where a number is expected: `checker_tokens/src/checked.rs` |  | searched |
| `values.md#operators/a-name-standing-unapplied` | checker | `checker/src/expression.rs` (the lambda over the binders of the type expected) |  | searched |
| `values.md#operators/hoisting` | checker | `checker/src/front.rs`, `checker_tokens/src/in_front.rs` |  | searched |
| `values.md#loop` | rules | `typing/src/join.rs` (the join point), `checker/src/loops.rs`, `checker/src/labels.rs` |  | searched |
| `values.md#loop/written-variables` | checker | `checker/src/loops.rs`, `checker/src/writes.rs` (the telescope of written variables; LUS2001 at the first call that does not fit) | The paragraph *a-local-with-an-address* (no rule of its own, its lead-in has no period) is here: no verdict; Restates `memory.md#a-local-with-an-address` for a loop. | searched |
| `values.md#loop/invariants` | several | `checker/src/loops.rs:1700` (LUS2022 for an invariant that runs), the count's `Obligation::Defaulted` (LUS2022 for a binder) |  | searched |
| `values.md#loop/calls` | checker | `checker/src/loops.rs:343` (`break` with more than one value is LUS2008), `checker/src/paths.rs` `broken` (LUS2027) |  | searched |
| `values.md#loop/where-a-call-stands` | several | `checker/src/loops.rs:324` (LUS5002); `count/src/replay` (`LoopCallNotInTailPosition` said by `checker_report/src/usage.rs:34`) | LUS5002 has a checker site and a fault of the count; which cases each takes was not read. The paragraph *where-nothing-runs* (no rule of its own, its lead-in has no period) is here: no verdict; Part of the rule above (a lead-in with no period, merged into the text of `#loop/where-a-call-stands`). | searched |
| `values.md#loop/exits` | checker | `checker/src/loops.rs`, `checker/src/meetings.rs` (the exits are a meeting) | The paragraph *after-the-loop* (no rule of its own, its lead-in has no period) is here: no verdict; Lead-in with no period; text of `#loop/exits`. | searched |
| `values.md#loop/tokens` | checker | `checker_asking/src/heads.rs`, `checker/src/loop_heads.rs` (what is carried) |  | searched |
| `values.md#loop/the-carried-type` | checker | `checker_asking/src/heads.rs` (`where_it_stands`, simultaneous rounds), `checker/src/loop_heads.rs` | A proposer's decision; the rules check each call against the join point's telescope. | searched |
| `values.md#loop/what-is-written` | checker | `checker_asking/src/heads.rs` |  | searched |
| `values.md#loop/how-it-ends` | rules | `checker/src/measure.rs` (items 1 and 2: lists, then the inferred measure, LUS5005); `checker/src/loops.rs`; item 3 as `concurrency.md#waits/a-turn-that-waits`; item 4: `typing/src/join.rs` (a call that gives, at an `Effects` the loop carries, `progressed` of the trace that binder has at the head, where the join point carries `Obligations(_, .Nil)`), `typing/src/termination.rs` (`Passed::Progressed`, read through the casts of the head), `checker/src/servers.rs` proposes it where the trace at the head taken off the trace at the call holds an event `Observable` holds of, `checker/src/measure.rs` passes the maker's fuel at such a call (the turns left); library `effects.lus` (`Observable`, `Progress`, `progressed`) | The events left before an N-th event, the first of the pair, are no core term: the rules take the call on the type of `progressed`, as a turn that waits on `waited`. The paragraph *unbounded* (no rule of its own, its lead-in has no period) is here: rules; `typing/src/join.rs` (`carries_obligations`), `checker_state/src/termination.rs` (LUS5003) | read |
| `values.md#loop/the-translation` | rules | `typing/src/join.rs`, `checker/src/labels.rs` (the label for the code after a part that jumps) |  | searched |
| `values.md#constants-and-keys` | rules | `count/src/constant.rs`, `count/src/replay/closed.rs` (closed, computed), `rules/src/copies.rs` (copies) |  | searched |
| `values.md#constants-and-keys/grammar` | checker | `checker/src/expression.rs:884`, `functions.rs:274`, `local.rs:303,674`, `definition.rs:871` (LUS2018 where `constant` stands out of place); `Wrong::KeyOutOfPlace` (`typing`) | The positions of `constant` are decided by the checker in five places and by a rule (`KeyOutOfPlace`) for keys. | searched |
| `values.md#constants-and-keys/one-modality` | rules | count `Obligation::Copied` (`ConstantUsedOnce`, LUS2018), `replay/closed.rs:230` (`NotClosed`, LUS2030) |  | searched |
| `values.md#constants-and-keys/value-forms` | rules | `count/src/replay/closed.rs`, `count/src/replay/compiled.rs` |  | searched |
| `values.md#constants-and-keys/what-is-closed` | rules | `count/src/log.rs` (the closed bit of a slot), `replay/closed.rs` |  | searched |
| `values.md#constants-and-keys/computing` | rules | `count/src/replay/closed.rs:314,318` (`Stuck`, LUS2029, the head that stopped it), `checker_report/src/usage.rs:275` | The paragraph *in-code-that-runs* (no rule of its own, its lead-in has no period) is here: no verdict; Lead-in with no period; its LUS2035 is `CheckerMemoryEscapes` of `replay/closed.rs:316`. | searched |
| `values.md#constants-and-keys/what-runs` | rules | `count/src/replay/compiled.rs` (what is compiled; a binder that runs has a layout) |  | searched |
| `values.md#constants-and-keys/the-address-of-a-constant` | checker | `checker/src/places.rs`, `checker/src/cells.rs` (`.pointer` of a constant with its `Frozen`, `constant_address`, `constant_frozen` roles) |  | searched |
| `values.md#constants-and-keys/keys` | rules | `typing/src/keys.rs`, `count/src/replay/closed.rs` (LUS2030 at a call that is compiled), `rules/src/copies.rs` |  | searched |
| `values.md#constants-and-keys/what-is-chosen-at-compile-time-belongs-to-a-definition` | several | `rules/src/copies.rs` (`Cycles`, LUS6004 `InstanceGrows`) and `checker/src/definition.rs:637` (says it); `checker_state/src/termination.rs` ("an instance binder that grows around the cycle", `instances.growing()`, which skips the lists); `checker/src/local.rs` (a local function with keys is a member of its own, lambda lifting, LUS2018 at `:303,674`); `Wrong::KeyOutOfPlace` | LUS6004 is the rules' (`copies.rs`); the checker reads the same growth to decide not to search lists. | searched |
| `values.md#constants-and-keys/constants-that-change` | rules | count fault `ConstantWrittenOnUndecidedPath` (LUS2034), said by `checker_report/src/usage.rs:60`; its maker not located |  | searched |
| `values.md#constants-and-keys/the-checkers-memory` | rules | `values/src/evaluate.rs`, `conversion/src/equation.rs` (allocators and reads by the equations of their declared types; `freeze_bytes` named in `equation.rs:664`), `values/src/value.rs:773` (an address of the checker's memory); `count/src/replay/closed.rs:316` (LUS2035) | `tests/constants/checker_memory.lus` shows it runs; read only as the module comments. | searched |
| `values.md#constants-and-keys/functions-the-checker-runs` | rules | `conversion/src/checked.rs`, `checker/src/functions.rs:274` (LUS2018 for a kind beside `constant U`), `checker/src/local.rs:303` (a local one names no local) |  | searched |
| `values.md#constants-and-keys/what-the-checker-evaluates` | rules | `conversion/src/equation.rs` (the rule of the equation of a declared function; one side of a `Decision`; the lanes of a vector), `conversion/src/floats.rs` |  | read (equation.rs comment) |

## tokens.md (29 rules)

The search for tokens is a proposer's search by the architecture: the
checker finds a token and writes each move as a call of the library,
which the rules type and count as any call. So a verdict of the search
(LUS4018, LUS4019, LUS4020, LUS4008) has no rule behind it: where the
search answers wrongly, the rules see a call that types and counts, or
not. These rows say `checker` for that reason, by design.

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `tokens.md#private-constructors` | checker | `checker_state` `CheckerState::may_write` (the one lookup every way of writing a constructor goes through), `names/src/names.rs` `Module::field`, the search asking `may_write` before it builds or opens (architecture.md, Modules) | The promise that every value of the type comes out of its module rests on the checker by design: the rules check nothing of visibility. | read (`may_write`) |
| `tokens.md#the-search-for-tokens` | checker | `checker_tokens/src/lib.rs` (the search) |  | searched |
| `tokens.md#the-search-for-tokens/a-request` | checker | `checker_tokens/src/request.rs`, `checker_asking/src/token_requests.rs` |  | searched |
| `tokens.md#the-search-for-tokens/candidates` | checker | `checker_tokens/src/request.rs` (`at_class`, `of_class`), `checker_asking/src/unify.rs` `tokens_here`, `tokens_at` |  | read (request.rs 30-80) |
| `tokens.md#the-search-for-tokens/facts` | checker | `checker_tokens/src/facts.rs`, `checker_search/src/token_facts.rs`; LUS4020 `checker_tokens/src/errors.rs` |  | searched |
| `tokens.md#the-search-for-tokens/the-search` | checker | `checker_tokens/src/lib.rs`, `request.rs`, `errors.rs` (LUS4018, LUS4020) |  | searched |
| `tokens.md#the-search-for-tokens/the-address` | checker | `checker_tokens/src/address.rs`, `checker_tokens/src/relation.rs` (how two addresses stand, LUS4008), `checker_asking/src/addresses.rs` |  | searched |
| `tokens.md#the-search-for-tokens/where-the-search-runs` | checker | `checker_tokens/src/stages.rs` (the stage of tokens; LUS2002 where none or several answer at the end of the statement) |  | searched |
| `tokens.md#the-search-for-tokens/where-the-hypotheses-contradict` | checker | `checker_tokens` `contradicts`, `refuted_in_front`; `checker/src/meetings.rs` (`End::Refuted`, `unreached`) | Another reader of "no value reaches here", beside the count's (see `theory.md#rules`). | searched |
| `tokens.md#the-search-for-tokens/a-request-that-waits` | partial | `checker_tokens/src/waiting.rs` (`pressed_once`, `still_reserved`), `checker/src/meetings.rs` `pressed`; LUS9004 `checker_asking/src/unify.rs` `waits_not_yet` | **partial**: `waits_not_yet` is LUS9004 "what is read here is fixed later, and the compiler does not wait for it there yet": a part that cannot wait yet for the search's moves or the measure (its comment cites unit 26 of a plan). Not probed. | read (`waits_not_yet`) |
| `tokens.md#the-search-for-tokens/what-a-request-takes` | checker | `checker_tokens/src/moves.rs` (parts taken, halves for open requests), `checker_tokens/src/mend.rs`, `pieces.rs`; LUS4019 at `checker_tokens` (five sites), `checker_search` (one) |  | searched |
| `tokens.md#the-search-for-tokens/the-moves` | several | `checker_tokens/src/moves.rs` `moved_through` (the moves as calls through an instance of a trait of `memory.lus`); a field step cut and mended by a rule: `typing/src/divided.rs`, `checker_tokens/src/divided.rs`; a view: `typing/src/cell_views.rs`, `checker_tokens/src/viewed.rs` | The cut by field and the two moves of a view are rules (no declaration states them); the others are calls of the library. | searched |
| `tokens.md#the-search-for-tokens/cutting-and-mending` | checker | `checker_tokens/src/mend.rs`, `pieces.rs`, `sliced.rs` |  | searched |
| `tokens.md#the-search-for-tokens/by-field` | several | `typing/src/divided.rs` (rule), `checker_tokens/src/divided.rs`, `checker_tokens/src/pieces.rs` |  | searched |
| `tokens.md#the-search-for-tokens/by-range-and-by-cell` | checker | `checker_tokens/src/sliced.rs` (LUS4008 for an edge not decided) |  | searched |
| `tokens.md#the-search-for-tokens/by-part` | checker | `checker_tokens/src/moves.rs` (`split`, `joined` through `Fractional`); `Splits` decided by `checker_search/src/judgment.rs` |  | searched |
| `tokens.md#the-search-for-tokens/opening` | checker | `checker_tokens/src/lib.rs:1061` and `checker/src/records.rs`, `expression.rs:1860` (LUS4022) |  | read (`held_where_hidden`, LUS4022 site) |
| `tokens.md#the-search-for-tokens/building` | checker | `checker_tokens/src/called.rs` (`built`, a value of a type with every entry left out), `CheckerState::may_write` |  | searched |
| `tokens.md#the-search-for-tokens/an-address-that-is-a-match` | checker | `checker_tokens/src/cases.rs` (a request answered under each case) |  | searched |
| `tokens.md#the-search-for-tokens/what-the-checker-knows-of-the-tokens-it-holds` | checker | `checker_search/src/token_facts.rs` (the five facts, `bounded`, `apart`, `agree`, `below_frozen`, `placed`) | Each fact is a call of a tracked function of the library the rules type. | searched |
| `tokens.md#the-search-for-tokens/frozen` | checker | `checker_tokens/src/frozen.rs` (`thaw`), `checker/src/refreezing.rs`, `checker/src/paths.rs` `closed` (frozen again at the end of a path) |  | searched |
| `tokens.md#the-search-for-tokens/bytes` | checker | `checker_tokens/src/reinterpreted.rs` (through `Reinterpretable`), `checker_search/src/valid.rs` (`Valid`, `Kept`, LUS3005) |  | searched |
| `tokens.md#a-look` | rules | `count/src/looks.rs` (tokens read and not taken: each held in the program, once, none used before the point the look needs them; LUS4001, LUS4021) |  | searched |
| `tokens.md#traits-and-instances` | rules | a trait is a `type`; an instance a value: no code of its own beyond the table |  | searched |
| `tokens.md#traits-and-instances/the-table-of-instances` | checker | `checker_asking/src/instances.rs` (the lookup by the head of the type; premises filled in turn, LUS2001 for a premise met again on the path at `:180,223,313`); `checker_state/src/attributes.rs` (LUS1015); the rules check the instance as a key (architecture.md, Traits and instances) | The table is the checker's by design. | searched |
| `tokens.md#traits-and-instances/from-where-an-instance-counts` | checker | `checker_asking/src/instances.rs`, `names` (the instances of the blocks before) |  | searched |
| `tokens.md#traits-and-instances/coherence` | checker | `checker_state/src/attributes.rs:437`, `checker/src/definition.rs` (LUS1007 for a slot written twice) |  | searched |
| `tokens.md#traits-and-instances/operators` | checker | `checker/src/operators.rs`, `checker_search/src/decisions.rs` ("An operation is the field of an instance") |  | searched |
| `tokens.md#traits-and-instances/a-trait-with-a-type-in-it` | checker | `checker_tokens/src/called.rs` `left_out` (a binder whose type is not known waits; a token found where the call ends) |  | searched |

## memory.md (29 rules)

Most of memory.md is the library (`memory.lus`): a read, a write, an
allocation are calls of externals whose types say what they ask, typed
by the rules as any call. The rows name the code that is the
compiler's own: the four forms built in (`#what-is-built-in`), the
paths, the cell of a local, and the layout.

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `memory.md#addresses` | rules | `conversion/src/addresses.rs` (`address_step`, one reader of a step), `checker_tokens/src/relation.rs` (same or apart, for the search) | Two allocations apart: read by the search's relation and by decided equality (`checker_search/src/equality.rs`). | searched |
| `memory.md#a-cell-and-its-content` | rules | `memory.lus` (`Content`), `typing/src/cells.rs`; LUS2024 for `.Uninitialized` as a value: `checker_tokens/src/called.rs:578` |  | searched |
| `memory.md#access` | several | the library's `read`, `write`, `move_out` types (`Full`, part 1), decided by `checker_search/src/contents.rs` (`Full`, LUS4005 `not_full`); and in an erased position by `checker/src/cells.rs:422,712` and `checker/src/tags.rs:81` (LUS4005 where `content_value` gives no `.Initialized`) | **Whether a content is full** is decided by the decider of `Full` where code runs and by `content_value` reading `.Initialized(v)` as written where nothing runs (`checker/src/cells.rs:404-427`, `:700-717`, `checker/src/tags.rs:70-85`). They agree on this branch: the probe `memory-access-full-where-nothing-runs.lus` and `tests/memory/full_where_nothing_runs.lus`, a cell whose content is a variable `c` with `Full(c)` in scope, are accepted where code runs and where nothing does, and refused in both where nothing says the content is full. | read; probe |
| `memory.md#forgetting` | several | `checker_tokens/src/moves.rs:558,617,655` (`forgotten` through `Forgettable`, LUS4006 at `:655`); `typing/src/cells.rs:2340` (`Wrong::NotForgettable`); `checker/src/root_module.rs:535` (LUS4006 for `main`) |  | searched |
| `memory.md#paths` | checker | `checker/src/places.rs` (one place: root and steps; LUS2038 at `:849,859`, LUS2016 at `:836`), `checker/src/cells.rs:557` (LUS2038), rules' `Wrong::NoCell` (`typing/src/cells.rs:559`) | LUS2038 "`.pointer` on what is no place": three checker sites and one rule. | read (places.rs comment) |
| `memory.md#a-local-with-an-address` | checker | `checker/src/cells.rs` (the cell made in the frame, `alloca`/`cell`/`end_cell` roles, LUS4018 at `:409,693`), `checker/src/paths.rs` `closed` (the cell ended at the end of the path) | The cell is the checker's by the text ("The cell of a local with an address is the checker's too"). | searched |
| `memory.md#records` | rules | `count/src/replay/uses.rs` (a record counted by its fields), `conversion/src/telescope.rs` (`record_by_constructor`, which the rule of a field and the type of a field that waits, `convert.rs` `type_of_waiting`, both read), `checker/src/records.rs` (LUS4022 at `:127,272`) | A type that waits on a field of a value of a `type` with an index is a type: `tests/memory/fields_of_a_record_with_an_index.lus`. | searched |
| `memory.md#a-record-in-a-cell` | rules | `typing/src/cells.rs` (the frame, the address of a field), `conversion/src/addresses.rs` | Built in by the text. | read (cells.rs comment) |
| `memory.md#the-cells-of-the-fields` | rules | `typing/src/cells.rs`, `conversion/src/mentions.rs` |  | searched |
| `memory.md#views` | rules | `typing/src/cell_views.rs` (the two moves of a view, one rule), `checker_tokens/src/viewed.rs` |  | searched |
| `memory.md#the-shell` | rules | `typing/src/cells.rs`, `typing/src/divided.rs` |  | searched |
| `memory.md#the-cut` | rules | `typing/src/divided.rs`, `checker_tokens/src/pieces.rs` (where the search cuts) |  | searched |
| `memory.md#the-mend` | several | `typing/src/divided.rs`, `checker_tokens/src/mend.rs` (LUS4005 at `:176`, LUS4019 at `:197`), `checker_tokens/src/pieces.rs:430` |  | searched |
| `memory.md#an-index` | rules | `typing/src/cells.rs` |  | searched |
| `memory.md#a-variant-in-a-cell` | several | `checker/src/starts.rs` (a write that starts a constructor, LUS4018 at `:251,274`, LUS4019 at `:265`), `checker/src/tags.rs` (LUS4018 at `:46,64,180`), `typing/src/tags.rs` |  | searched |
| `memory.md#arrays` | rules | `conversion/src/class.rs` `array_class`, `conversion/src/layout.rs` (LUS6002), `memory.lus` |  | read (`array_class`) |
| `memory.md#the-length-of-a-content` | rules | `checker_search/src/contents.rs` `length_step`, arithmetic hole (LUS3001) |  | searched |
| `memory.md#at-an-index` | checker | `checker_tokens/src/sliced.rs` (cut and mend by range and cell), `checker/src/places.rs` (`Element`) |  | searched |
| `memory.md#layout` | rules | `conversion/src/layout.rs` (`layout(T)` as data), `layout_node.rs` |  | searched |
| `memory.md#size-and-alignment` | rules | `conversion/src/layout.rs` |  | searched |
| `memory.md#floats` | rules | `conversion/src/floats.rs`, `values/src/floats.rs`, `conversion/src/equation.rs` (the externals of `floats.lus` on literals) |  | searched |
| `memory.md#vectors` | checker | `checker/src/literals.rs` (a list literal of exactly the count of lanes; `[e; n]` is `splat`), `conversion/src/equation.rs` (`lane`); probe `memory-vectors.lus`: 3 items and `[7; 5]` at `u32x4` are LUS2001, 4 items and `[7; 4]` accepted |  | searched (probe) |
| `memory.md#parts` | rules | `memory.lus` definitions; `conversion/src/reading.rs` (parts read by decided arithmetic) |  | searched |
| `memory.md#rationals` | rules | `rationals.lus`; `conversion/src/reading.rs` |  | searched |
| `memory.md#one-address-at-another-type` | rules | `memory.lus` `retype` and its laws; `conversion/src/addresses.rs` (`retype` a step of an address), `checker_tokens/src/reinterpreted.rs` |  | searched |
| `memory.md#the-record-of-a-field` | checker | `memory.lus` `outer`; LUS2011 where `field` is no address of a field: not located |  | searched |
| `memory.md#the-number-of-an-address` | rules | `memory.lus` (four functions), `checker_tokens/src/relation.rs` |  | searched |
| `memory.md#bytes` | rules | `checker_search/src/valid.rs` (`Valid`, `Kept`, LUS3005), `conversion/src/rep.rs` (`rep(T, value)`), `checker_tokens/src/reinterpreted.rs` |  | searched |
| `memory.md#what-is-built-in` | no verdict |  | Lists the four forms built in; each has its row above. | read |

## proofs.md (43 rules)

A decided hole is searched by a decider of the checker
(`checker_search`) and written as a `decided` term or a proof the rules
check (`typing/src/decided.rs`, `work/src/certificate.rs`,
`writer/src/proof.rs`). That is the architecture's division: the
search proposes, the rules decide. A row says `rules` where the rules
check what the search found, and names both.

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `proofs.md#proofs` | no verdict |  | Says what a proposition and a proof are; the rules are `theory.md#rules` (rule 4). | read |
| `proofs.md#decided-holes` | rules | `checker_search/src/deciders.rs` (one driver: a decider by the role of the goal's head), `typing/src/decided.rs`, `writer/src/proof.rs` |  | searched |
| `proofs.md#decided-holes/one-value` | rules | `conversion/src/convert.rs` `one_value`, `checker_tokens/src/stages.rs` (the stage of the value of a type) |  | searched |
| `proofs.md#decided-holes/one-constructor` | rules | `checker_search/src/deciders.rs` (each field a hole), rules check |  | searched |
| `proofs.md#decided-holes/under-parameters` | rules | `checker_search/src/deciders.rs` (a function type opened into hypotheses) |  | searched |
| `proofs.md#decided-holes/contradiction` | rules | `checker_search/src/deciders.rs` `contradicted` | Used by `checker/src/statements.rs` `contradiction_bound` and the search for tokens (see `theory.md#rules`, where a path has ended). | searched |
| `proofs.md#decided-holes/cases` | rules | `checker_search/src/cases.rs` (proof by cases, its budget `splits`) |  | searched |
| `proofs.md#decided-holes/disjunction` | rules | `checker_search/src/disjunction.rs` |  | searched |
| `proofs.md#decided-holes/when` | checker | `checker_tokens/src/stages.rs` (the stage of decisions, after unification and before defaults; a hole that waits on an unknown asked again once it is solved) | When a hole is decided is a proposer's schedule. | searched |
| `proofs.md#decided-holes/failure` | checker | each decider's error (`checker_search`: LUS3001 `decided.rs`, LUS3002 `equality.rs`, LUS3003-3007 `judgment.rs`, LUS3008) | The failure of a search is the checker's to say; nothing is accepted by it. | searched |
| `proofs.md#decided-holes/the-term` | rules | `typing/src/decided.rs` (the rule of a decided term), `rules`' `asked.rs` (`Wrong::Unread`: a hypothesis no step reads is refused), `work/src/certificate.rs` |  | searched |
| `proofs.md#decided-arithmetic/goals` | rules | `conversion/src/goals.rs` `goal_read` (the one reader of a goal's head), `conversion/src/reading.rs` |  | searched |
| `proofs.md#decided-arithmetic/terms` | rules | `conversion/src/reading.rs` (the reading into a problem; `stated_operation`), `conversion/src/atom_keys.rs` (two atoms that convert are one unknown), `checker_asking/src/views.rs` (a view: `view_of`, of a former applied or taking no argument, whose instance the table holds) | One reading, run by the search and by the rule (architecture.md, Decided holes). | searched; `view_of` read |
| `proofs.md#decided-arithmetic/hypotheses` | rules | `checker_asking/src/unify.rs` `hypotheses_in_scope` (one answerer, `DECIDERS`), `checker_search/src/held.rs` |  | searched |
| `proofs.md#decided-arithmetic/the-facts-of-products` | rules | `checker_search/src/decided.rs`, `decide/src/simplex.rs`; probe `proofs-decided-arithmetic-products.lus`: `2 <= x`, `3 <= y` give `6 <= x * y`; `x * y == y * x` |  | searched (probe) |
| `proofs.md#decided-arithmetic/outcomes` | rules | `checker_search/src/decided.rs` (LUS3001 with a counterexample, LUS3008 not decided); the same probe: over `Rational`, `p < q` gives `p < { p + q } / 2` | "The procedure is complete on both sorts": not checked beyond the probe. | searched (probe) |
| `proofs.md#contents` | rules | the rules of computation of the prelude over lists, `content_past_length_is_uninitialized` and `update_past_length_keeps_it` (a cell out of range, a write out of range) among them; `checker_search/src/conditional.rs` (each condition a part, of the procedures alone where it has a decision, split on where they leave it open; no instance made under a condition), `cases.rs` `split_decision` (the failing side among the values of the error) | Read sentence by sentence on `rules/open-items`, each with its programs (`read-theory-proofs-concurrency.md`, `proofs.md#contents`). | read |
| `proofs.md#contents/full` | several | `checker_search/src/contents.rs` (`Full`, LUS4005 `not_full`); `checker/src/cells.rs`, `checker/src/tags.rs` (a read where nothing runs) | The disagreement with the erased read that `memory.md#access` names is gone: the probe `memory-access-full-where-nothing-runs.lus` and `tests/memory/full_where_nothing_runs.lus` are accepted where code runs and where nothing does. | read; probe |
| `proofs.md#contents/filled` | rules | `checker_search/src/contents.rs` (`Filled`, `FilledCells`; a record, a tuple, a `type` of several constructors at one of them and a value at `Unaligned` field by field, `by_fields`, the proof a tuple of the fields' proofs the rules check against the goal) | Read sentence by sentence on `rules/open-items`, each with its programs. | read |
| `proofs.md#decided-equality` | rules | `checker_search/src/equality.rs` (the congruence closure), `decide/src/closure.rs`, `writer/src/proof.rs` (the explanation written as a term the rules type) |  | searched |
| `proofs.md#decided-equality/two-procedures` | rules | `checker_search/src/equality.rs` and `decided.rs` (equalities shared to a fixpoint; an argument of a type with a view asked by its numbers, `numbers_of_pair`, and a value of one shared by `ViewEqual`, `shared`) |  | searched; the views read |
| `proofs.md#decided-equality/constructors` | rules | `checker_search/src/equality.rs` (constructors taken apart through the rows of `Equal`; two values of one constructor, or two tuples, made one where their fields are, the proof the row of their equality, `congruence_of_fields`; a value of a tuple type or of a `type` of one constructor, an index or none, read as the constructor at its fields, `eta`; a constructor of a `type` with an index read at the indices of the type of its node, its fields compared, `head_of`), `checker_tokens/src/proof_casts.rs` (`proved`: a proof written out checked at the equation it proves) | Records with proofs, several constructors, a parameter, a constructor under another, one side written, an index: `tests/equality/records_with_proofs.lus`, `constructors_with_proofs.lus`, `constructors_with_an_index.lus`. The equation of the indices of a value is not read (`proofs.md`, Decided equality). | read |
| `proofs.md#decided-equality/inversion` | several | `checker_search/src/equality.rs` (inversion in the closure); `checker_asking/src/unify.rs` (inversion in unification, `syntax.md#application/unification`) | Two implementations of "a call that waits on a `match` whose cases give distinct constructor heads is inverted": the closure's and the solver's. Their conditions were not compared. | searched |
| `proofs.md#decided-equality/differences` | rules | `checker_search/src/equality.rs` |  | searched |
| `proofs.md#decided-equality/fixed-arguments` | checker | `checker_tokens/src/request.rs` and `address.rs` (an argument a request fixes proved the same by conversion, then by decided equality) |  | searched |
| `proofs.md#no-size/a-tag` | rules | `conversion/src/constructors.rs` `needs_tag` (one place: two constructors that may meet, by the unification of their results); `typing/src/matching.rs` `own_needs_tag`, `count/src/matching.rs` `tagged` read it |  | read |
| `proofs.md#no-size/nosize` | rules | `conversion/src/judgment.rs` (the walk), `checker_search/src/judgment.rs` (premises, LUS3003) |  | searched |
| `proofs.md#equal-types` | checker | `checker_tokens/src/checked.rs` `checked` (the one place a part meets a type it does not fit; the cast written along a proof in scope or a decider), `checker_tokens/src/proof_casts.rs`; LUS2001 `checker_tokens/src/checked.rs:287` | Where a cast is written is the proposer's; the rules type the cast. | searched |
| `proofs.md#valid` | rules | `checker_search/src/valid.rs` (the hole of `Valid`, LUS3005), checked by the rules as a decided term |  | searched |
| `proofs.md#valid/the-hole` | rules | `checker_search/src/valid.rs` |  | searched |
| `proofs.md#valid/the-bytes-of-a-value` | rules | `bytes.lus` `to_bytes`; `conversion/src/rep.rs` |  | searched |
| `proofs.md#valid/the-bound-of-an-address` | rules | `checker_search/src/valid.rs` (`Bounded`, `held_bounded` role) |  | searched |
| `proofs.md#valid/kept` | rules | `checker_search/src/valid.rs` (`Kept`, `.Alone`, `.Exact`) |  | searched |
| `proofs.md#valid/an-empty-cell-over-bytes` | rules | `bytes.lus` `as_uninitialized`; `checker_search/src/equality.rs` (LUS3002) |  | searched |
| `proofs.md#valid/the-number-of-a-piece` | rules | `bytes.lus` `value_piece`, `frozen_keeps_piece` (laws of the library, not roles: the compiler reads `piece` as a role, `checker_search/src/valid.rs:1549`) |  | searched |
| `proofs.md#valid/plain` | rules | `conversion/src/judgment.rs` (`Plain` by the walk), `checker_search/src/judgment.rs` (LUS3005) |  | searched |
| `proofs.md#valid/the-length` | rules | `checker_search/src/valid.rs`, `contents.rs` `length_step` |  | searched |
| `proofs.md#depth` | rules | `conversion/src/judgment.rs` (`depth` read off a type), `checker_search/src/judgment.rs` (LUS3006) |  | searched |
| `proofs.md#splits` | rules | `conversion/src/judgment.rs`, `checker_search/src/judgment.rs` (LUS4019 for `Splits`) |  | read (judgment.rs comment and error table) |
| `proofs.md#objective` | rules | `conversion/src/judgment.rs`, `checker_search/src/judgment.rs` (LUS3007) |  | read (as above) |
| `proofs.md#capturable` | rules | `conversion/src/judgment.rs`, `count/src/replay/captured.rs` |  | searched |
| `proofs.md#onevalue` | rules | `conversion/src/judgment.rs`, `checker_search/src/judgment.rs` (LUS3004) |  | searched |
| `proofs.md#the-classical-module` | rules | `classical.lus`; LUS4003 for a `match` on a proof of `Or` in code that runs (`count/src/replay/runs.rs`), LUS2029 for a `constant` stuck at choice |  | searched |

## concurrency.md (12 rules)

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `concurrency.md#concurrency` | no verdict |  | Says where the tokens are declared. | read |
| `concurrency.md#invariants` | rules | the content `P` of an `Invariant` is a `lowest tracked Type` by the library's declaration, refused by the levels (`theory.md#universes`, probe `theory-universes-lowest.lus`); `depth(P(name)) < level` by `conversion/src/judgment.rs` and `checker_search/src/judgment.rs` (LUS3006) |  | searched |
| `concurrency.md#invariants/an-atomic-invariant` | rules | `count/src/replay/region.rs` (the atomic region: one atomic instruction, a machine operation on values and the resolution of a prophecy at no cost, LUS4024 `StepWhereOpened`), `typing/src/known.rs` `instruction` (`on_values` of the declaration, `#[operation_on_values]`, which `rules/src/declaring.rs` `operation_on_values_fits` admits; the roles of the atomic instructions and `resolve`), `typing/src/declarations.rs` `declared_class` (`Obligation::NoOpened`: a declaration that runs and takes or gives an `Opened`) | One engine of the replay; what an operation on values is, its declaration says. | read (region.rs comment, declarations.rs 54-100) |
| `concurrency.md#invariants/a-sequential-invariant` | rules | `count/src/replay/region.rs` (LUS4029 `InstructionNotAdmitted`) |  | read (comment) |
| `concurrency.md#invariants/masks` | several | `rules` end of a block: `of_its_thread` (a field of a `type`, said at `checker/src/definition.rs:2624`, LUS4025); `checker_search/src/judgment.rs:246` (`NoMask` as a goal, LUS4025); `conversion/src/judgment.rs` (the walk); the other three places (state of `spawn`, content of an invariant, kept part of a `Trade`) by the library's types asking `NoMask` | One walk; two askers (the rules for a field of a `type`, the decider for a goal). | searched |
| `concurrency.md#waits` | no verdict |  | Introduces the section. | read |
| `concurrency.md#waits/obligations` | rules | library (`threads.lus`: `spawn`, `make_signal`, `set_signal`); `rules/src/known.rs:552` (`Known::Obligations`); `typing/src/join.rs:346-390` (an `unbounded` loop carries `Obligations(_, .Nil)`) | The role table has `Obligations` and `Signal`, not `spawn`, `make_signal`, `set_signal`, `Below`, which `library.md#roles` lists as roles: they are read by their types alone. | searched |
| `concurrency.md#waits/levels` | rules | library |  | searched |
| `concurrency.md#waits/a-wait` | rules | library (`Below(level, owed)` a hole of decided arithmetic) |  | searched |
| `concurrency.md#waits/a-turn-that-waits` | rules | `typing/src/join.rs` (a call that gives, at a binder, a wait made of that binder is a turn that waits), `typing/src/termination.rs` (`Passed::Waited`: the known `waited` applied, its `Obligations` the binder itself, its signals naming no binder); `checker/src/waits.rs` proposes the wait where an observation made since the loop's entry is of a named signal, `checker/src/measure.rs` passes the maker's fuel at such a call; library `threads.lus` (`WaitsOn`, `Observed`, `observe`, `waited`, `Unset`) | The bound on the turn after a wait holds by construction: a loop's measure is an order of its own, under the measures of what is around it, which a call of those from inside the loop goes down by from their own head. `mutex.lus`'s `lock` is no such loop (`failing.md`). | read |
| `concurrency.md#waits/an-observation` | rules | `count/src/replay/region.rs` (an observation, `Instruction::Observation`, after the region's instruction, once for it, else LUS4031 `ObservationOutsideStep`); library `threads.lus` (`observe`, `Unset` from `make_signal` to `set_signal`) |  | read |
| `concurrency.md#atomics/facts-of-a-thread` | rules | `conversion/src/judgment.rs` (`Objective`), `typing/src/proposition.rs` (a fact of a thread is no proposition: a field not objective, LUS2047) |  | searched |
| `concurrency.md#atomics/orders` | rules | `atomic.lus` (the order a key, its proposition computed on the key), decided arithmetic (LUS3001) |  | searched |

## library.md (7 rules)

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `library.md#system-library` | checker | `cli/src/sources.rs` (`std.prelude` and `std.fixed_integers` bare in every file), `names/src/names.rs` |  | searched |
| `library.md#system-library/the-target` | checker | `cli/src/target.rs` (the module `std.target` written for the run; no `target.lus` read) | `luminus build` and `luminus run`, which the text names, do not exist: `cli/src/arguments.rs` `USAGE` has `check`, `dump core` and `codes` only (backend). | read (USAGE) |
| `library.md#system-library/files` | no verdict |  | A table of which file holds what. | read |
| `library.md#roles` | partial | `names/src/role_table.rs` (`roles!`, one table; the expected type of each role), `checker_state/src/roles.rs` (the one lookup; LUS1015 at `:180,209`), `checker/src/expected_types.rs` `fits_expected`, `rules/src/known.rs` (the shape of a role the rules read), `luminus_values/src/enumerations.rs` (constructors read by place) | **The text lists roles the table does not have**: `Invariant`, `Below`, `make_signal`, `set_signal`, `spawn`, `join`, `Trade`, `make`, `create`, `cast`, `from_bytes`, `with_address`, `freeze_bytes`, `layout_apart`, `value_piece`. The library declares exactly the roles of the table (compared by script: 279 and 279). Each of these is read by its type alone, so nothing is lost. | read (table vs text by script) |
| `library.md#main` | several | `typing/src/main_type.rs` `main_fits`, `left_in_main` (the three types, the binders entered under, what the body may leave; LUS6005, LUS4006); `checker/src/root_module.rs` (proposes the binders; LUS2041 for a mention of `main` in code that runs, at `:126,151`, by name); `cli/src/check.rs:971` (LUS6005 for a root module with no `main`) | LUS2041 is decided by the checker alone. | read (both module comments) |
| `library.md#the-trace` | rules | `checker_asking/src/log_entries.rs` (`did` found by taking `done` off, through the opposite monoid of `append`, at an exit and at a call of a loop); role `Observable` (`names/src/role_table.rs`, its shape checked where `effects.lus` declares it); `Progress(did)` the hole of a turn's progress, decided where the call stands (`checker/src/servers.rs`); the verdict as `values.md#loop/how-it-ends` | `Observable` says yes of every `.Read`, and `system.lus`'s `read` and `recv` write one where they fail (`failing.md`). | read |
| `library.md#the-stack` | checker | `checker/src/cells.rs` (`alloca` role: the cell of a local with no `Allocation`, ended at the `}`), `checker/src/paths.rs` `closed` |  | searched |

## compilation.md (8 rules)

The backend is not built (`compiler/crates/luminus_backend`, 24 lines).
What a rule of this file asks of the check is listed with its place.

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `compilation.md#compilation` | backend |  | What runs and what is erased; the classes are `theory.md#classes`. | read |
| `compilation.md#layout` | rules | `conversion/src/layout.rs` (the layout as data, the backend's table), `rules/src/copies.rs` (LUS6002 at a copy, said by `checker_report/src/copies.rs`) | The layout rules the checker needs are built; the code is backend. | searched |
| `compilation.md#instances` | rules | `rules/src/copies.rs` (copies from every definition that runs; LUS6008 `InstanceErasesBinderRead`), backend for the code |  | searched |
| `compilation.md#control` | backend |  |  | read |
| `compilation.md#values` | backend |  |  | read |
| `compilation.md#symbols` | backend |  | `luminus build`/`run` do not exist. | read |
| `compilation.md#atomics` | backend |  |  | read |
| `compilation.md#declared-functions` | rules | `rules/src/crossing.rs` (how a declared function crosses to C: LUS6010, LUS6013, LUS6015), `checker_asking/src/crossing.rs`, `cli/src/check.rs` `symbols_agree` (LUS6006 across modules); the instructions of the backend's table: backend |  | searched |

## errors.md (7 rules)

errors.md says what a run is and what it reports. Its rules are kept by
the diagnostics and the command.

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `errors.md#errors` | checker | `diagnostics/src/code.rs` (the codes, each once), LUS9003, LUS9004 (`checker/src/expression.rs` `not_built`) |  | read (code.rs table) |
| `errors.md#terms` | checker | `checker_report/src/printer.rs` (a term written as the source would write it) | The printer writes `_` for both types of a mismatch of two `type`s that nothing binds (probe `syntax-inductive-types-a-type-inside-another-value.lus`). | searched |
| `errors.md#messages` | checker | `diagnostics/src/diagnostic.rs` (`Message`, a template and its values) |  | searched |
| `errors.md#what-a-run-reports` | partial | `cli/src/check.rs` (`reached_failures`, the order by height then path, `not checked`), `checker` (a part that failed stands as a value assumed) | A forward declaration that failed with LUS9004 is not read as a declaration, and its definition is then LUS1007, an error that rests on the first (probe `syntax-definitions-attributes.lus`). | searched |
| `errors.md#warnings` | checker | `diagnostics/src/text.rs`, `json.rs`, `cli/src/arguments.rs` (`--deny-warnings`) |  | searched |
| `errors.md#fixes` | checker | `cli/src/fix.rs` (rounds), `diagnostics/src/fix.rs` (`FixRound`) |  | searched |
| `errors.md#limits` | partial | `work/src/run.rs` (`Limits`), `values/src/limits.rs`; LUS9002 from `blame` (`Wrong::Bound`) and twelve sites | **Absent**: "A definition raises its budgets in its source by the attribute `budget`": the attribute is read and placed (`checker_state/src/attributes.rs`) and no stage reads it, as `compiler/architecture.md` (Limits) says itself. Not probed. (`architecture.md` names a LUS9005 for a `constant`; no such code exists and the text says LUS9002.) | searched |

## README.md (7 rules)

| Rule | State | Places | What the code does, what is missing | How |
|---|---|---|---|---|
| `README.md#luminus` | no verdict |  |  | read |
| `README.md#luminus/grounds` | no verdict |  | A principle of the rules, no verdict of its own. | read |
| `README.md#principle` | no verdict |  |  | read |
| `README.md#what-is-trusted` | rules | `rules/src/admitted.rs`, `rules/src/ends.rs` (LUS7001 where a block the rules accepted is refused at admission) |  | searched |
| `README.md#what-is-guaranteed/safety` | no verdict |  | The sum of the rules of `memory.md`, `tokens.md` and `theory.md`. | read |
| `README.md#what-is-guaranteed/ending` | rules | `checker/src/measure.rs`, `typing/src/termination.rs`, `typing/src/join.rs` | Restates `values.md#loop/how-it-ends`. | read |
| `README.md#what-is-guaranteed/waits` | rules | library (`threads.lus`), `typing/src/join.rs` (an `unbounded` loop carries `Obligations(_, .Nil)`; a turn that waits) | Restates `concurrency.md#waits`, and a loop that spins and waits on a signal is accepted as ending (`concurrency.md#waits/a-turn-that-waits`). | read |
