# What remains between the compiler and `language/`

Checked at `fbd24043f`: `refactor/no-second-pass` at `ee42513c0` with
`rules/open-items` merged, which brought Contents built. Every probe named
here was run on that tip with `compiler/target/debug/luminus check --root
std=library FILE`; the programs of `tests/` named here were checked the
same way, one at a time, and their answers compared with their marks.
`probes/` is `scratchpad/health/probes/`; a probe marked new was written
in this session. The one build among them,
`library-main-devices-of-a-module/`, was run as a test of several files
under `tests/` and taken out after. A row is one case of the text that
the compiler does not answer as the text says. A piece is a set of rows
one session can build whole.

Sources: `scratchpad/health/rules.md` (at `e30b22be4`),
`scratchpad/health/read-theory-proofs-concurrency.md` (A),
`scratchpad/health/read-syntax-values-memory-tokens.md` (B),
`scratchpad/specification/failing.md`, and the two lists of
`luminus_cli/tests/coverage.rs`.

## The counts

| What | Count |
|---|---|
| Rules, by the enumeration of `coverage.rs` | **312** (310 when `rules.md` was written; since then `syntax.md#inductive-types/a-declared-type` and `concurrency.md#waits/the-librarys-lock`) |
| Rules read case by case (a table of cases in A or B) | **105** (64 in A, with Contents read again on `rules/open-items`, and 41 in B) |
| Rules not read case by case | **207**, in 5 batches |
| Cases of the read rules | 717: 268 name a program of `tests/`, 260 only a probe, 189 no program |
| Items of the sources | 98: 21 built, 5 holding, 32 standing as rows, 22 under a decision, 9 not checked, 7 of the structure, 1 in the batches, 1 the defects that stay on `failing.md` |
| Rows that stand (cases missing) | **32**, in 13 pieces: 31 from the items of the sources, 1 (row 12.8) found on the way |
| Decisions open | **21** |
| `rules_have_programs` | 4 rules, all of `compilation.md` (piece 13) |
| `sections_have_refusals` | 30 pairs: 29 refused by a program whose diagnostic names another section (decision 20), 1 a fault (piece 6) |

The 98 items are counted in the last table of this document, one line
each. "Holding" means a program tried answers as the text says, though
the source thought it might not.

## The pieces to build, in order

Order: what another piece waits on first, then how many programs that can
be written the piece opens. Piece 12 waits on row 1.2 of piece 1, which is
the only piece another waits on; pieces 9, 10 and 12 wait on a decision.
Nothing else waits. Contents, the piece that stood first, was built while
this was written (items 2, 3 and 26). A row names the sentence, the
program, what the compiler says, what the text says, and where the case
would go. "No program found" means the code names the case and no program
that reaches it was found.

### 1. The forms LUS9004 names

5 rows, 4 modules. Three have no program yet: the first step is to find
one or to show the site is a fallback. Row 1.2 is waited on by row 12.2.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 1.1 | syntax.md#application/constructors: a constructor with nothing to give its type is LUS2025 | `probes/syntax-application-constructors.lus`, `value` (`.Some(value = 1).value`) | LUS9004 "what follows this constructor" | LUS2025 | `luminus_checker/src/expression.rs:1125` |
| 1.2 | syntax.md#definitions/attributes: `#[log]` before a forward declaration | `probes/syntax-definitions-attributes.lus` | LUS9004, then LUS1007 at the definition | accepted | `luminus_checker/src/definition.rs:759` |
| 1.3 | syntax.md#inductive-types/a-type-inside-another-value: a step after `Self(...)` of a member at closed locals | no program found: `probes/syntax-inductive-types-a-step-after-self.lus` (`self(k = p).r` in a local function that closes over a local) is accepted | — | accepted | `luminus_checker/src/expression.rs:1548` |
| 1.4 | values.md#operators/propositions-over-numbers: `!=` deciding two numbers | no program found: `probes/values-operators-propositions-over-numbers.lus` (`!=` at `u64`, `i32`, `Natural`) is accepted | — | accepted | `luminus_checker/src/operators.rs:975` |
| 1.5 | theory.md#rules, rule 6 and syntax.md#blocks/bindings: a call that is no term is bound in front of its statement | no program found (`failing.md`: reached only where a step taken up has no place) | LUS9004 where a new value stands and no statement takes the part | accepted, or LUS4021 | `luminus_checker/src/front.rs`, `no_statement_takes`, and its seven callers |

### 2. Captures and the facts a capture reads

2 rows, 3 modules. Opens the 16 errors of `library/logical.lus` and the
workarounds of `linked_list.lus` and `logical.lus` (`failing.md`). The
mechanism exists: a capture is judged by `Capturable` with the facts of
its environment (`count/src/replay/captured.rs`, `JudgedFacts::Among`), and
the congruence of two values of one constructor is the row of their
equality, which holds no lambda.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 2.1 | syntax.md#functions/what-no-lambda-captures: "A hole decided inside mentions only what its goal and its hypotheses mention" | `tests/equality/congruence_at_a_type_variable.lus`, `calls` | LUS4028 at line 21: the certificate of a congruence of two calls is a lambda over the other arguments | accepted | `luminus_checker_search/src/equality.rs` (the certificate of `congruence`): `congruence_with` of what is held, or the family of an `ap`, a type position |
| 2.2 | proofs.md#objective, read by proofs.md#capturable: "an erased field of a record in scope is one" | `tests/judgments/objective_in_a_field.lus` | LUS4028 at line 16 | accepted | `count/src/replay/captured.rs` (the facts among the locals of the environment, not their fields); `luminus_checker_search/src/judgment.rs` |

### 3. An operator where nothing runs

2 rows, 2 modules. Opens `arc.lus` 796, 1094, 1103, 1126 and every proof
that writes an operator at a type with an instance. The mechanism exists:
the fix of LUS2016 writes `instance.field(a, b)` where code runs.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 3.1 | values.md#operators/where-an-operator-stands: "Its operation is erased at `Natural` [...] and in erased or tracked code [...]. Where its operation is erased, an operator at a type to which the table gives no instance of its trait is LUS2001" | `tests/traits/operators_through_an_instance_where_nothing_runs.lus` | LUS2001 "takes two numbers" at 13, 14, 16, 20, 25, 27 | accepted: the field of the instance | `luminus_checker/src/operators.rs`, `arithmetic` |
| 3.2 | the same sentence, "in erased or tracked code", for a comparison | `tests/usage/comparison_in_a_tracked_function.lus` | LUS4001 at 8 and 18: the comparison is the call that runs, which asks a value of an erased operand | accepted | `luminus_checker/src/operators.rs` (the comparison written as the call that runs) |

### 4. A top-level value whose type the checker finds

1 row, 1 or 2 modules. Every instance written as the text writes one at
the top level, `Order(u64).(...)`, with a lambda in it. The mechanism
exists: the same value with its type written, or inside a body, is
accepted.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 4.1 | tokens.md#traits-and-instances: "an instance is a value [...] `Order(u64).(...)` where nothing gives it" | `probes/tokens-traits-and-instances-fault.lus` (`first = Wrap.Make(f = function (a) { a });`); `tests/traits/operator_before_its_instance.lus` | LUS9003 "what the compiler reads at `luminus_count/src/replay/compiled.rs:186` is malformed"; then LUS2001 at the use of the instance | accepted | where the checker writes the value of a top-level definition with no written type (`luminus_checker/src/definition.rs`), as `compiled.rs` reads it |

### 5. The hypotheses a branch states

2 rows, 3 modules. Opens every `match` on an action whose branch needs
what the call's result says. The mechanism exists: the default branch
states no hypothesis where no role is played, and a scrutinee that is no
name is abstracted as a binding with no name (`checker_tokens/src/motives.rs`).

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 5.1 | syntax.md#match/refinement: "A call that is no term stands in no type; a hole reads it as the call, with the hypothesis of the branch" | `probes/syntax-match-refinement-a-call-that-is-no-term.lus`, `by_call` (new) | LUS3001 at `v + 1`: the call's `small` is not read through `Equal(call.found, .Some(v))`; bound first (`bound`) it is accepted | accepted | the binding in front of the scrutinee (`luminus_checker/src/front.rs`), the abstraction (`checker_tokens/src/motives.rs`), the hypotheses of the hole (`checker_asking/src/unify.rs`, `hypotheses_in_scope`) |
| 5.2 | syntax.md#match/the-hypotheses-of-a-branch: "a run where no declaration plays them states no hypothesis" | `probes/no-roles/main.lus`, checked with no root `std` | LUS1004 at the `match` with an equation left | accepted | `checker_tokens/src/motives.rs:100`, `equal_of_role` (`checker_asking/src/library.rs`) |

### 6. The cut of a content that is a variable

1 row (two programs), 2 modules. Closes the one pair of
`sections_have_refusals` that is not a matter of naming (tokens.md LUS4005).

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 6.1 | tokens.md#the-search-for-tokens/cutting-and-mending and memory.md#the-mend: an access whose content is not full is not opened (LUS4005); an empty access is cut into empty accesses | `tests/tokens/opened_not_full.lus` (`unknown`), `tests/memory/mend_of_a_cell_half_written.lus` (`half`) | LUS9003 "the checker wrote a term its own rules refuse: Cut" | LUS4005 | the search's proposal of a cut (`luminus_checker_tokens`, `pieces.rs`), against `luminus_typing/src/cells.rs`, `cut_pieces` |

### 7. Rules of a goal at any head

1 row, 2 modules. Opens every program that states rules of a goal for a
former of its own, as `Sorted`. The mechanism exists: the driver of goals
reads rules at a head that has a decider (`Full`).

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 7.1 | theory.md#conversion-and-equality/rules-of-a-goal: "The head need have no decider: a former a program declares [...] takes rules of a goal in its file" | `tests/computation/rules_of_a_goal.lus`, `merged` | LUS2002 at 16 | accepted | `luminus_checker_search/src/conditional.rs`, `deciders.rs` (the driver asked only at a head with a decider) |

### 8. `[.Uninitialized; n]` where code runs

1 row, 1 module. Opens `table.lus` 38, 43, 48, 60. The mechanism exists:
where nothing runs the checker writes the list of cells seen as the array
(`sized`).

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 8.1 | memory.md#a-cell-and-its-content: "`.Uninitialized` stands in types, in `[.Uninitialized; n]` [...]"; values.md#literals/lists-and-arrays | `tests/memory/uninitialized_as_a_value.lus`, `empty` | LUS2024 at 5 | accepted | `luminus_checker/src/arrays.rs`, `repeated`: an item of `Content(T)` takes the path of `sized` |

### 9. Traces taken off by a law (after decision 16)

2 rows, 3 modules. Opens a server loop whose turn calls functions of
unknown trace before it puts. No mechanism reads a law of the monoid in a
server turn; the head's casts of the same law exist.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 9.1 | values.md#loop/how-it-ends, item 4 (a server loop) | `tests/loops/server_after_calls.lus` | LUS5005 at 12 | accepted | `luminus_checker/src/servers.rs` (a turn read as a server turn only where no law is read) |
| 9.2 | syntax.md#where-paths-meet/logs | `tests/loops/trace_after_a_call.lus` | LUS2001 at 16 | accepted | `checker_asking/src/log_entries.rs` (taking `d` off `append(d, .Prepend(.Put, t))` regroups by associativity, and the cast written is refused) |

### 10. Decided arithmetic at the rational sort, and long products (after decision 4)

2 rows, 4 modules. Opens failing goals over `Part` and `Rational`, and
products of more than eight factors. The procedure proves goals at the
rational sort; what is missing is its outcome and its counterexample.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 10.1 | proofs.md#decided-arithmetic/outcomes: "Both sorts are decidable, and the procedure is complete on both. Without a product the goal holds, or the error is a counterexample (LUS3001) [...] `m/n` in lowest terms for each of the rational sort" | `probes/proofs-decided-arithmetic-outcomes.lus`, `rational`, `part` | LUS3008 "a product of numbers that are not closed", showing tops and bottoms of 0 | LUS3001 with `m/n` | `luminus_conversion/src/reading.rs` (a value of `Part` or `Rational` read through its top and its bottom, which are products), `luminus_checker_search/src/decided.rs` |
| 10.2 | proofs.md#decided-arithmetic/the-facts-of-products: "each fact that names a product or a factor [...] times each proper divisor of the product" | `probes/proofs-decided-arithmetic-the-facts-of-products.lus` (new): eight factors accepted, `nine` | LUS3008 | accepted | `luminus_decide/src/products.rs`, `DIVIDED = 8` |

### 11. `main` under the tokens of the whole program

1 row, 1 module. A device declared in a module the root reaches.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 11.1 | library.md#main: "the whole `Device` of each declared value of type `Pointer(T)`" | `probes/library-main-devices-of-a-module/` (new; a build, run as a test of several files under `tests/`) | LUS4018 at `poke()`: `UART0` is declared in `board.registers` and `main` does not import it; imported, it is accepted | accepted | `luminus_checker/src/root_module.rs`, `declared_addresses`, which reads the names in scope of the root module, not every module reached |

### 12. What a run reports (after piece 1 and decision 20)

8 rows, about 5 modules. These are errors, which come after the language
is finished: the verdict of each program is right or a refusal; its code,
its data or the errors beside it are not.

| Row | Sentence | Program | Compiler | Text | Where |
|---|---|---|---|---|---|
| 12.1 | errors.md#what-a-run-reports: every error that rests on no other is reported | `tests/elaboration/errors_apart.lus`, `tests/usage/class_errors.lus`, `tests/actions/local_with_an_address.lus` | one error per definition; LUS3001 where the faults it rests on are LUS4021 | each error | `luminus_checker/src/definition.rs` ("a definition that fails gives one error") |
| 12.2 | the same: an error that rests on another is not reported | `probes/syntax-definitions-attributes.lus` | LUS1007 after the LUS9004 of row 1.2 | the first alone | `luminus_checker/src/definition.rs` (a declaration that failed is not read as one) |
| 12.3 | values.md#constants-and-keys/computing: "that is the one error" | `probes/values-constants-and-keys-functions-the-checker-runs.lus` (LUS2029 and LUS2030 on one term); `probes/values-operators-propositions-over-numbers.lus`, `mixed` (LUS4002 and LUS2029) | two errors on one term | one | `luminus_count/src/replay/closed.rs:80-88` |
| 12.4 | proofs.md#valid/the-length: "LUS3005, with the counterexample" | `probes/proofs-valid-the-length.lus`, `short` | LUS3005 "not read as a value", no counterexample | LUS3005 with it | `luminus_checker_search/src/valid.rs` (the value read before `long`) |
| 12.5 | proofs.md#valid/plain: a type that is not plain is LUS3005 | `probes/proofs-valid-plain.lus`, `no_byte_cells` | LUS3001 (the instance's premise `0 < size(T)`) | LUS3005 | `luminus_checker_search/src/judgment.rs` (an instance's premise that is no judgment) |
| 12.6 | proofs.md#valid/the-bytes-of-a-value: "A byte no rule reads fails the hole, and the error names it" | `probes/proofs-valid-the-bytes-of-a-value.lus`, `half`, `tagged`, `cells_erased` | LUS3005 "the length is not shown" | LUS3005 naming the byte | `luminus_checker_search/src/valid.rs` |
| 12.7 | proofs.md#decided-equality/constructors with theory.md#conversion-and-equality/equality (`Equal` at a proposition is `Unit`) | `tests/equality/decided_errors.lus`, `held_apart`, `told_apart` | LUS2008, LUS2014 (the rules refuse the certificate) | LUS3002, LUS3001 | `luminus_checker_search/src/equality.rs` (injectivity and disjointness asked of a proposition) |
| 12.8 | values.md#constants-and-keys/keys: what a keyed term owes is decided "by cases where its type is finite", with proofs.md#decided-arithmetic/outcomes (the counterexample) | `probes/values-constants-and-keys-keys-by-cases.lus` (new), `sum_over` | LUS3001 showing `natural(x) = 1`, `power_of_two(bits(w)) = 2`, values no width has | LUS3001 at the case that fails, `w = .Bits8` | `luminus_checker_search/src/decided.rs` (the counterexample of the first reading, not of the case that failed) |

### 13. The backend

4 rows of `rules_have_programs`, and four more rules of `compilation.md`
not read. `luminus_backend` is 24 lines; `luminus build` and `luminus run`,
which library.md#system-library/the-target names, do not exist.

| Row | Rule | What a program needs |
|---|---|---|
| 13.1 | compilation.md#compilation | a program that runs |
| 13.2 | compilation.md#values | the same |
| 13.3 | compilation.md#symbols | the same, and `luminus build` |
| 13.4 | compilation.md#atomics | the same |

## Decisions

Each is a place where the text contradicts itself or is silent, checked
against the text at this tip. What established languages do is said only
where known without a search.

| # | Where | Reading one | Reading two | The code | Elsewhere |
|---|---|---|---|---|---|
| 1 | A token used by one branch and not another | theory.md#classes/counting: LUS4001 | syntax.md#where-paths-meet: LUS4023 | LUS4023 (`probes/theory-classes-counting.lus`, `one_branch`); a `linear` value LUS4001 | |
| 2 | `Splits` of a `tracked` former | proofs.md#splits: an instance of `Fractional`, and the arguments the walk enters split | theory.md#what-a-type-is-made-of/a-declared-former: the instance stands in the place of the walk | the second (`probes/proofs-splits.lus`, `wrapped`, accepted); `Access` splits by its instance's premise | Iris's `Fractional` is an instance proved for each predicate, so the instance stands for the predicate whole |
| 3 | `Equal` of two function types of one kind that differ in a mark | theory.md, the table: the equality of parameters and results, which `u64` against `u64` proves | theory.md#classes: two function types are one "mark for mark" | `Empty` (`probes/theory-conversion-and-equality-equality.lus`, `marks`); the sound reading | |
| 4 | The counterexample at the integer sort | proofs.md#decided-arithmetic/outcomes: "a natural number for each of the integer sort" | an `Integer` atom may be negative | `-1` (`probes/proofs-decided-arithmetic-outcomes.lus`, `integer`) | |
| 5 | A disjunction goal: a constructor of no field, and a field that is no goal form | proofs.md#decided-holes/disjunction: "holds goal forms and nothing else" | a case of no field is proved; any proposition is a field | a constructor of no field is no case, LUS2002 (`no_field`); any proposition is a field (`other_field`, accepted) | |
| 6 | `cast` reflexivity: "where `A` and `B` convert" | convert with no unknown solved | convert once unknowns are solved | the first: the cast waits | |
| 7 | A failing `Equal` goal at a number type | decided arithmetic, LUS3001 | decided equality, LUS3002 | LUS3001 | |
| 8 | theory.md#universes/variance: "the global of a `type` statement is its former applied to its parameters" and "a lemma is compared by its body" | verdicts of their own | descriptions with none | no code reads either | |
| 9 | theory.md#what-a-type-is-made-of: "Each property is read by one walk" | positivity is such a property | positivity reads a type as written, by a walk of its own | the second (`luminus_rules/src/positive.rs`, which says why) | |
| 10 | syntax.md#inductive-types/positivity: `Self` in an argument of a former of the cycle | "another former", followed by its body | an index-like place where no type of the cycle stands | refused, LUS5004 (`probes/syntax-inductive-types-positivity-cases.lus`, `Forest`) | Coq nests through a parameter of an inductive outside the mutual block only; the types of one block share their parameters, so the case does not arise there |
| 11 | syntax.md#termination/in-a-record: a record that holds what may not end "may be a key" | it may | the next bullet: in a `constant` it stands only as an argument of a former or the base of a projection | the second, LUS5003 (`probes/syntax-termination-in-a-record.lus`, `as_key`) | |
| 12 | values.md#literals/integers: "`natural(1)` and `.Successor(.Zero)` are definitionally equal" | an example of the view of a literal | a program, which has no width | `natural(1)` as written is LUS2002 (`probes/values-literals-integers.lus`) | |
| 13 | memory.md#the-cells-of-the-fields: a field mentions "after evaluation with definitions folded" | as the text | as written | as written (`luminus_typing/src/cells.rs:12`); not probed | |
| 14 | memory.md#addresses: "A cell of no size is at any address", and two allocations are "apart whatever their types" | an empty cell is apart from nothing | apart whatever its size | apart whatever the size (`luminus_conversion/src/addresses.rs`); its one reader is the relation of tokens, where it is sound | |
| 15 | tokens.md#traits-and-instances/from-where-an-instance-counts: a block between a declaration of an instance and its definition that reads the table without naming either | it reads the blocks before it, so not the instance | the instance counts from its declaration | the first: LUS2002 (`tests/traits/declared_ahead.lus`, `used_early`) | Haskell has no order of instances in a module |
| 16 | values.md#loop/how-it-ends, 4: a server loop where nothing runs | accepted as anywhere | refused, or checked that only a function that runs makes an event `Observable` holds of | the first, and nothing checks the second (`scratchpad/specification/README.md`, Open) | |
| 17 | library.md#roles lists as roles `Invariant`, `Below`, `make_signal`, `set_signal`, `spawn`, `join`, `Trade`, `make`, `create`, `cast`, `from_bytes`, `with_address`, `freeze_bytes`, `layout_apart`, `value_piece` | each is a role, so `#[role(...)]` stands on it | they are read by their type alone and play no role | the table has none of them (`luminus_names/src/role_table.rs`); `#[role(Below)]` is LUS1015 | rustc's lang items are only the items the compiler reads |
| 18 | syntax.md#functions/capture-by-the-result: "decided under its binders" | with no fact of the scope | with the facts of the environment | the second (`captured.rs`, `JudgedFacts::Among`) | |
| 19 | memory.md#layout: where `layout` is stuck | the text's list | the list and a size of `2^64` bytes or more | the second (`luminus_conversion/src/layout.rs:37-41`) | |
| 20 | Which section a diagnostic names, for the 29 pairs of `sections_have_refusals` that a program refuses | the section that states the code, which the diagnostic names now (LUS4001 is Classes for every count) | the rule the check was asked by | the first; the map then fails for each section that restates a code | |
| 21 | concurrency.md#waits/a-wait: "A lock, a `join`, a bell and a loop that spins are waits" | a bell is a form of the library | an example of a wait | the library has no bell | |

The 29 pairs of decision 20: concurrency.md#atomics LUS3001; library.md#main
LUS4001; library.md#the-stack LUS4006, LUS4019; memory.md#a-cell-and-its-content
LUS2024; memory.md#a-variant-in-a-cell LUS3002; memory.md#arrays LUS6002;
memory.md#the-length-of-a-content LUS3001; memory.md#floats LUS2029;
proofs.md#decided-holes LUS4001; proofs.md#valid LUS3002;
proofs.md#the-classical-module LUS2029, LUS4003; syntax.md#definitions
LUS2001; syntax.md#inductive-types LUS2018; syntax.md#functions LUS2014,
LUS4001; syntax.md#match LUS4001; syntax.md#blocks LUS2001;
syntax.md#where-paths-meet LUS4001; syntax.md#tuple-types LUS2059;
theory.md#where-marks-are-written LUS2001, LUS2019, LUS4001;
tokens.md#the-search-for-tokens LUS2002; values.md#literals LUS4001;
values.md#loop LUS2001, LUS2012, LUS4001. Four are new since `failing.md`
listed them (arrays, floats, decided-holes, the classical module's LUS4003):
each has a program (`tests/memory/no_layout.lus`,
`tests/literals/nan_in_a_constant.lus`,
`tests/propositions/tracked_function_to_a_proposition.lus`,
`tests/propositions/classical_module.lus`) whose diagnostic names
compilation.md, values.md#constants-and-keys, theory.md#classes and
theory.md#rules. The thirtieth, tokens.md#the-search-for-tokens LUS4005, is
row 6.1.

## The rules not read case by case

207 rules, in five batches. Each batch is one part of the compiler, and
at most the size the two readings did (54 and 63 rules); batch 5 is
smaller, since most of its rules give no verdict or are the backend's. The
batches are from the places `rules.md` names. A rule with no
verdict of its own (an introduction, a definition of words) is read in one
row. Rules not listed here are read: they have a table in A or B.

### Batch 1. Names, entries and forms: syntax.md, its first half (50)

Code: `luminus_syntax` (parser, lexer), `luminus_checker` (`definition.rs`,
`call.rs`, `expression.rs`, `signatures.rs`, `functions.rs`,
`constructors.rs`, `local.rs`, `environment.rs`, `some.rs`, `tuples.rs`),
`luminus_checker_state` (`resolve.rs`, `attributes.rs`), `luminus_names`,
`luminus_cli` (`sources.rs`, `order.rs`), `checker_tokens/src/called.rs`,
`stages.rs`, `luminus_typing/src/declarations.rs`, `binders.rs`.

- syntax.md#grammar, `/where-a-statement-stands`, `/parentheses`,
  `/a-result`, `/function`, `/a-part`, `/tokens`
- syntax.md#definitions, `/attributes`, `/declarations`, `/declared-types`,
  `/the-top-level`
- syntax.md#application/the-callee, `/written-and-implicit`, `/one-order`,
  `/names-at-a-callee-that-runs`, `/_-at-a-call`, `/what-is-left-out`,
  `/a-proposition-left-out`, `/defaults`, `/keys`, `/_-in-a-signature`,
  `/a-written-log-where-one-is-found`, `/some-value-of-a-type`, `/lambdas`,
  `/constructors`, `/a-constructor-with-its-type`, `/holes`
- syntax.md#inductive-types, `/a-records-constructor-with-no-name`,
  `/a-type-inside-another-value`, `/parameters-and-indices`,
  `/a-declared-type`, `/taking-a-value-apart`, `/parameters-left-out`
- syntax.md#functions, `/the-result`, `/lambdas`, `/a-lambdas-environment`,
  `/self-in-a-lambda`
- syntax.md#tuple-types/class, `/not-a-resource`, `/one-field`, `/one-entry`
- syntax.md#modules-and-visibility, `/roots-and-paths`,
  `/a-module-is-a-value`, `/a-pattern-on-a-module`, `/the-graph`,
  `/seeing-and-naming`

### Batch 2. Paths, loops and how they end (40)

Code: `luminus_checker` (`rows.rs`, `meetings.rs`, `paths.rs`,
`statements.rs`, `writes.rs`, `loops.rs`, `labels.rs`, `loop_heads.rs`,
`measure.rs`, `servers.rs`, `waits.rs`, `casts.rs`), `checker_asking`
(`heads.rs`, `log_entries.rs`), `checker_tokens/src/motives.rs`,
`luminus_typing` (`matching.rs`, `join.rs`, `termination.rs`, `holds.rs`,
`tags.rs`), `luminus_checker_state/src/termination.rs`,
`luminus_rules/src/termination.rs`, `luminus_count` (`replay.rs`,
`replay/uses.rs`, `replay/region.rs`, `looks.rs`), `library/threads.lus`,
`mutex.lus`, `effects.lus`.

- syntax.md#match, `/a-branch-that-contradicts`, `/the-motive`, `/usage`,
  `/a-path-that-has-ended`, `/a-match-on-an-address`, `/tokens`,
  `/patterns`, `/rows`, `/as`
- syntax.md#blocks, `/writes`
- syntax.md#where-paths-meet, `/tokens-leave`, `/each-path-is-asked`,
  `/parts-that-differ`, `/cycles`, `/what-only-a-path-has`, `/logs`,
  `/the-trace`
- syntax.md#termination, `/structural`, `/a-measure`, `/may-not-end`
- values.md#loop, `/written-variables`, `/invariants`, `/calls`,
  `/where-a-call-stands`, `/exits`, `/tokens`, `/the-carried-type`,
  `/what-is-written`, `/how-it-ends`, `/the-translation`
- concurrency.md#waits, `/a-turn-that-waits`, `/an-observation`,
  `/the-librarys-lock`
- library.md#the-trace

### Batch 3. Cells and the search for tokens: tokens.md and memory.md (48)

Code: `luminus_checker_tokens` (all of it), `luminus_checker_search`
(`contents.rs`, `valid.rs`, `token_facts.rs`), `luminus_typing` (`cells.rs`,
`divided.rs`, `cell_views.rs`, `tags.rs`), `luminus_checker` (`cells.rs`,
`places.rs`, `records.rs`, `starts.rs`, `tags.rs`, `refreezing.rs`,
`literals.rs` for vectors), `luminus_conversion` (`addresses.rs`,
`layout.rs`, `rep.rs`, `reading.rs` for rationals),
`luminus_checker_asking/src/instances.rs`, `library/memory.lus`,
`bytes.lus`, `device.lus`.

- tokens.md#private-constructors
- tokens.md#the-search-for-tokens, `/a-request`, `/candidates`, `/facts`,
  `/the-search`, `/the-address`, `/where-the-search-runs`,
  `/where-the-hypotheses-contradict`, `/a-request-that-waits`,
  `/what-a-request-takes`, `/the-moves`, `/cutting-and-mending`,
  `/by-field`, `/by-range-and-by-cell`, `/by-part`, `/opening`, `/building`,
  `/an-address-that-is-a-match`,
  `/what-the-checker-knows-of-the-tokens-it-holds`, `/frozen`, `/bytes`
- tokens.md#traits-and-instances/the-table-of-instances,
  `/from-where-an-instance-counts`, `/coherence`, `/operators`,
  `/a-trait-with-a-type-in-it`
- memory.md#a-cell-and-its-content, `#access`, `#forgetting`, `#paths`,
  `#a-local-with-an-address`, `#records`, `#a-record-in-a-cell`, `#views`,
  `#the-mend`, `#an-index`, `#a-variant-in-a-cell`, `#arrays`,
  `#the-length-of-a-content`, `#at-an-index`, `#vectors`, `#rationals`,
  `#one-address-at-another-type`, `#the-record-of-a-field`,
  `#the-number-of-an-address`, `#bytes`, `#what-is-built-in`

### Batch 4. Values, operators, constants and the rest of the theory (41)

Code: `luminus_checker` (`literals.rs`, `operators.rs`, `decide.rs`,
`arrays.rs`, `front.rs`, `places.rs` for constants), `checker_asking`
(`instances.rs`), `luminus_count` (`constant.rs`, `replay/closed.rs`,
`replay/compiled.rs`, `replay/runs.rs`, `log.rs`), `luminus_values`
(`evaluate.rs`, `numbers.rs`), `luminus_conversion` (`equation.rs`,
`class.rs`, `convert.rs`, `cast.rs`, `computation.rs`, `constructors.rs`),
`luminus_rules/src/copies.rs`, `luminus_typing` (`proposition.rs`,
`forms.rs`, `verdict.rs`, `numbers.rs`, `keys.rs`),
`luminus_writer/src/rule_stands.rs`, `luminus_work/src/rules_in_force.rs`,
`checker_search` (`deciders.rs`, `equality.rs` for inversion, `judgment.rs`
for masks), `checker_tokens` (`checked.rs`, `proof_casts.rs`, `stages.rs`).

- values.md#literals, `/numbers`, `/parts-and-rationals`, `/strings`,
  `/lists-and-arrays`
- values.md#operators, `/at-which-type`, `/where-an-operator-stands`,
  `/floats`, `/addresses`, `/propositions`, `/propositions-over-numbers`,
  `/deciding-a-proposition`, `/numbers`, `/a-name-standing-unapplied`,
  `/hoisting`
- values.md#constants-and-keys/grammar, `/what-runs`,
  `/the-address-of-a-constant`,
  `/what-is-chosen-at-compile-time-belongs-to-a-definition`,
  `/the-checkers-memory`, `/what-the-checker-evaluates`
- theory.md#classes, `#where-marks-are-written`, `#rules`,
  `#what-a-type-is-made-of/a-declared-former`, `#the-class`,
  `#universes/blocks`, `#conversion-and-equality/declared-formers`,
  `/cast`, `/rules-of-computation`, `/rules-of-a-goal`
- proofs.md#proofs, `#decided-holes/when`, `/failure`,
  `#decided-equality/inversion`, `/fixed-arguments`, `#no-size/a-tag`,
  `#equal-types`
- concurrency.md#concurrency, `#invariants/masks`

### Batch 5. What a run is and reports, and the backend (28)

Code: `luminus_diagnostics`, `luminus_checker_report` (`printer.rs`,
`blame.rs`, `usage.rs`), `luminus_cli` (`check.rs`, `fix.rs`,
`arguments.rs`, `target.rs`, `sources.rs`), `luminus_work/src/run.rs`
(`Limits`), `luminus_names/src/role_table.rs`,
`checker_state/src/roles.rs`, `luminus_typing/src/main_type.rs`,
`luminus_checker/src/root_module.rs`, `luminus_rules` (`admitted.rs`,
`ends.rs`, `crossing.rs`, `copies.rs`), `luminus_backend`, `model/` for
what is trusted.

- errors.md#errors, `#terms`, `#messages`, `#what-a-run-reports`,
  `#warnings`, `#fixes`, `#limits`
- README.md#luminus, `/grounds`, `#principle`, `#what-is-trusted`,
  `#what-is-guaranteed/safety`, `/ending`, `/waits`
- compilation.md#compilation, `#layout`, `#instances`, `#control`,
  `#values`, `#symbols`, `#atomics`, `#declared-functions`
- library.md#system-library, `/the-target`, `/files`, `#roles`, `#main`,
  `#the-stack`

## What locks a rule

**What `coverage.rs` checks of a rule today.** Six things, each derived
at the run from the text and the programs:

- every mark `RULE` names a rule that exists;
- every rule of a file that says what is accepted (all but `README.md` and
  `errors.md`) has one accepting program: a top-level statement, or a file,
  marked with the rule and holding no mark of an error; or a `lus` block of
  its own that checks;
- every `lus` block of `language/` checks, each `error:` line refused with
  its code;
- every code of phases 0 to 6 is expected by some program or block;
- every section the table of codes cites names the code;
- every code a section names is reported by some program whose diagnostic
  names that section, or its file.

**What it does not check.** That a rule has a program for each of its
cases: one accepting statement locks a rule of twenty sentences. That a
sentence which names no code is refused where it should be. That a
refusal is for the rule: the refusal is counted per section, by the
section the diagnostic names, not per rule nor by the program's mark.
That a table of cases, where a reading made one, exists as programs: the
tables of A and B live in `scratchpad/`, which goes when the round closes,
and their probes are under `scratchpad/health/probes/`, which no run
checks. So today a rule can lose most of its cases to a reorganisation and
`coverage.rs` still passes.

**What a locked rule should mean.** Every case of the rule, each sentence
that gives a verdict, is a program of `tests/` whose marks state that
verdict: accepted, or refused with the code at the line. Then a
reorganisation that changes any verdict of the rule fails a test, and
nothing else needs to be kept. For that `coverage.rs` would need:

- a name for a case that lives beside the program and not in a list: a
  mark `//~ CASE "words of the sentence"` beside `//~ RULE`, whose words
  `coverage.rs` finds in the text of the rule (a sentence removed or
  rewritten fails its programs, so the text and the cases cannot drift);
- a rule is locked when every sentence of its text is quoted by some
  program's `CASE` mark; a sentence with no verdict of its own is quoted
  by the program of the sentence it explains. `coverage.rs` splits the
  text of a rule into sentences, as it already splits files into rules;
- the refusal check per rule and not per section: each code a rule names
  is reported by a program marked with that rule;
- the rules not locked yet, listed at each run as the two lists of today
  are, and failing the test while any is left: a sentence added to the
  text, or a program taken out, puts its rule back on the list.

**Today's count**, for the 105 rules read case by case (717 cases, counted
from the probe column of each table): 268 cases name a program of
`tests/`, 260 have only a probe under `scratchpad/health/probes/`, and 189
have no program at all (a case read in the code and not run). Some rows
that say "tests" name a folder and no statement, so 268 is an upper bound.
No rule is locked by the definition above: no `CASE` mark exists. The
first step of locking is to move the programs of the 260 cases that have
only a probe into `tests/` with their marks (a probe whose answer is a row
of this document goes in with its text's verdict and stays on
`failing.md`), and to write one for each of the 189.

## Every item of the sources, and its outcome

Outcomes: **built** (with what shows it), **holds** (a program tried
answers as the text says), **row** or **piece** (above), **decision**
(above), **not checked** (with why), **structure** (a place where the code
decides by a shape or keeps a second copy: no verdict changes; for the
reorganisation), **in the batches**, and **defects** (errors of a form the
compiler reads, which stay on `failing.md`).

| # | Source | Item | Outcome |
|---|---|---|---|
| 1 | A | Rational sort: a failing goal is LUS3008 | row 10.1 |
| 2 | A | `Filled` of a tuple or record not read field by field | built: `d2735328f`, `tests/memory/filled_by_field.lus`; `probes/proofs-contents-filled.lus` accepted |
| 3 | A | A cell out of range, a write out of range | built: `4f7b1b0e0`, `tests/computation/cells_out_of_range.lus`; `probes/proofs-contents.lus`, `out_of_range` and `write_past` accepted |
| 4 | A, rules.md | A lock and a loop that spins are no waits the checker proves; `lock` is `unbounded` | built: `732b44505` (the ticket lock), `tests/concurrency/lock_twice.lus`, `turn_that_waits.lus`; `library/mutex.lus` checks with no error |
| 5 | A | "A definition that may not end runs, whatever its result" has no code | holds: no program reaches it; an `unbounded` loop takes `Obligations` (LUS4018 without, `probes/values-constants-and-keys-computing.lus`, `spin`), whose binder makes its function run |
| 6 | A | Two sentences of Variance have no code | decision 8 |
| 7 | A | `region.rs` reads `Kind` and `List` by bare numbers | built: `4d87b2ca7` (`InvariantKind`, `ListForm`) |
| 8 | A | The closure tests the quotient's role itself | structure (`checker_search/src/equality.rs`; a proposer, its term checked) |
| 9 | A | Positivity is not a property of the one walk | decision 9 |
| 10 | A | Disjunction: a constructor of no field, any proposition a field | decision 5 |
| 11 | A | `telescope.rs` `one_value`, a second reader of one value | structure |
| 12 | A | `DIVIDED = 8` | row 10.2 |
| 13 | A | `same_sort` refuses more than the least levels | not checked: no program writes an expected type that is the sort of a `type` with a `max` of two sorts; A found none |
| 14 | A | Token by one branch, LUS4001 against LUS4023 | decision 1 |
| 15 | A | `Splits` of a tracked former | decision 2 |
| 16 | A | `Equal` of function types that differ in a mark | decision 3 |
| 17 | A | "A natural number for each of the integer sort" | decision 4 |
| 18 | A | `Valid`: the length with no counterexample | row 12.4 |
| 19 | A | `Plain`: an instance's premise is LUS3001 | row 12.5 |
| 20 | A | `Valid`: the byte no rule reads is not named | row 12.6 |
| 21 | A | `Less` at a system whose instance waits | not checked: the stage of instances fills it before the deciders, and no program was found that decides a hole first |
| 22 | A | A failing `Equal` at a number type: LUS3001 or LUS3002 | decision 7 |
| 23 | A | `cast` reflexivity with unknowns | decision 6 |
| 24 | A | Floats, addresses and arrays "compared as the types they stand for" have no row | not checked: the sentence names no verdict a program shows |
| 25 | A | Binder variance not checked to give every argument | not checked: every call gives every argument, so no program shows it |
| 26 | A | `pack(x)` at `Unaligned(U)` in `Filled` | built: `d2735328f` (a value at `Unaligned` field by field), `tests/memory/filled_by_field.lus` |
| 27 | A | Views of terms and of decided equality (partial) | built: `14e2a2ae9`, `tests/arithmetic/view_of_a_type.lus`, `view_shared_with_equality.lus` |
| 28 | A | The difference of `Natural` that holds its proof (partial) | built: `ae8d1c549`, `01b98eb6d`, `tests/arithmetic/difference_with_its_proof.lus` |
| 29 | A | A bell is a wait; the library has none | decision 21 |
| 30 | A | `convert.rs:121` says arithmetic is not there | structure (a stale comment) |
| 31 | B | A run with no `Equal` role: an equation left is LUS1004 | row 5.2 |
| 32 | B | A call that is no term read by a hole with the branch's hypothesis | row 5.1 (new probe) |
| 33 | B | The family of an `ap` walked as erased, the proof of a `cast` as a type | not checked: no source writes `ap`; row 2.1 is where it would show |
| 34 | B | "A hole decided inside mentions only what its goal and hypotheses mention" | row 2.1 |
| 35 | B | A proof a keyed term owes, by cases where the key's type is finite | holds: `probes/values-constants-and-keys-keys-by-cases.lus` (new): a literal and a sum at a key width accepted, `300` LUS2015 at `Bits8`, a sum that overflows LUS3001; its counterexample is row 12.8 |
| 36 | B | LUS2029 and LUS2030 on one term | row 12.3 |
| 37 | B | `first = Wrap.Make(f = function (a) { a });` is LUS9003 | row 4.1 |
| 38 | B | `labels.rs`: a token given back in the entry of a label | holds: `probes/values-loop-the-translation.lus` (new), an access carried through a label, read in a branch and after, accepted; the code's note stays |
| 39 | B | `refined_path` decides a path by its syntax | structure |
| 40 | B | The proof of a quotient's `match` is a function of three binders | structure (follows the text) |
| 41 | B | The parameters of `Quotient` read by place; the address of a declared value by `Table::Address`; the cycle found by the checker | structure |
| 42 | B | Positivity: a parameter of a former of the cycle | decision 10 |
| 43 | B | A record that may not end "may be a key" | decision 11 |
| 44 | B | `natural(1)` | decision 12 |
| 45 | B | Fields mention "after evaluation with definitions folded" | decision 13 |
| 46 | B | Cells of no size and allocations apart | decision 14 |
| 47 | B | Unification: "a proof that decided arithmetic decided is read by its goal" | not checked: B found no code and no program; batch 2 reads `unify.rs` |
| 48 | B | Capture by the result: whether facts of the scope count | decision 18 |
| 49 | B | `layout` stuck at a size of `2^64` bytes | decision 19 |
| 50 | B | A `Declaration` statement in a block is LUS9004 | holds: the parser says LUS0005 first (probe of this session, `external g: u64;` in a body) |
| 51 | B | 13 rules not read | in batches 2, 3 and 4 |
| 52 | rules.md | The roles the text lists that the table lacks | decision 17 |
| 53 | rules.md | `.Some(value = 1).value` is LUS9004 | row 1.1 |
| 54 | rules.md | `#[log]` before a forward declaration | row 1.2 |
| 55 | rules.md | `!=` deciding two numbers | row 1.4 |
| 56 | rules.md | A step after `Self(...)` | row 1.3 |
| 57 | rules.md | `waits_not_yet` and the five LUS9004 of the search (`lib.rs:942,961`, `waiting.rs:156,171`, `pieces.rs:709`, `reinterpreted.rs:409`) | built: `bfd7be9fe`; `tests/tokens/a_request_fixed_later.lus`, `an_address_fixed_later.lus`, `a_move_proof_fixed_later.lus` |
| 58 | rules.md | An inferred measure whose column read an unknown (`measure.rs:710`) | built: `bfd7be9fe` (the measure is decided where its paths meet); no program shows a column that waits |
| 59 | rules.md | `constant` in a part whose type was found late (`expression.rs:898`) | built: `tests/constants/read_after_its_statement.lus`; the site is now `no_statement_takes`, row 1.5 |
| 60 | rules.md | `front::no_statement_takes` LUS9004 | row 1.5 |
| 61 | rules.md | The nine fallbacks of LUS9004 (`statements.rs:679`, `expression.rs:435,1733`, `signatures.rs:182`, `operators.rs:370,433,651`, `definition.rs:1086,2415`) | holds: by `rules.md`'s reading the parser refuses each form first (LUS0001, LUS0005); item 50 ran one of them |
| 62 | rules.md | `#[budget(n)]` read by no stage | built: `da4e39c10`, `tests/elaboration/budgets.lus` (`architecture.md`, Limits, still says otherwise) |
| 63 | rules.md | A binder that runs found by unification is accepted | built: `e3581a58f`; `probes/syntax-application-what-is-left-out.lus` now LUS2008; `tests/elaboration/found_where_it_runs.lus` |
| 64 | rules.md | Two readers of "full" disagree where nothing runs | built: `133277afd`; the probe is accepted; `tests/memory/full_where_nothing_runs.lus` |
| 65 | rules.md | LUS2016 and LUS4021 for "no statement stands" | built: `7af6a461a`; LUS2016 has one site, `checker_asking/src/instances.rs` |
| 66 | rules.md | Levels of a cell of static memory, and no check over the whole program | not checked: it needs a build; `rules.md` read it only |
| 67 | rules.md | LUS1007 resting on a LUS9004 | row 12.2 |
| 68 | rules.md | `read` and `recv` write a `.Read` where they fail | built: `3c0d0d6e9` |
| 69 | rules.md | The backend; `luminus build`, `run` | piece 13 |
| 70 | rules.md | The 11 verdicts of the checker alone, and the 14 concepts decided in several places | structure, for the reorganisation |
| 71 | brief | `set_signal` of any signal owed | built: `9b8936a0f`, `tests/concurrency/signals_in_any_order.lus` |
| 72 | brief | Positivity through local functions | built: `4b34a759f`, `tests/inductive/through_a_local_function.lus` |
| 73 | brief | Congruence through a constructor | built: `bb3e1e45c`, `tests/equality/constructors_with_an_index.lus` |
| 74 | brief | `#[operation_on_values]` | built: `7f7289b11`, `tests/concurrency/region_operations.lus` |
| 75 | failing.md | An operator at a type with an instance where nothing runs | row 3.1 |
| 76 | failing.md | A comparison in a tracked function | row 3.2 |
| 77 | failing.md | `[.Uninitialized; n]` where code runs; `table.lus` | row 8.1 |
| 78 | failing.md | Rules of a goal at a head with no decider | row 7.1 |
| 79 | failing.md | A server turn after calls | row 9.1 |
| 80 | failing.md | A trace after a call | row 9.2 |
| 81 | failing.md | An instance declared ahead, read before its definition | decision 15 |
| 82 | failing.md | Devices of a module the root reaches | row 11.1 (new probe) |
| 83 | failing.md | The congruence of two calls captures; `logical.lus` | row 2.1 |
| 84 | failing.md | A fact in a field does not answer `Capturable` | row 2.2 |
| 85 | failing.md | Errors gathered by what each rests on | row 12.1 |
| 86 | failing.md | Decided equality takes a proposition apart | row 12.7 |
| 87 | failing.md | The cut of a content that is a variable | row 6.1 |
| 88 | failing.md | An instance at the top level whose type is found | row 4.1 |
| 89 | failing.md, spec README | A server loop where nothing runs | decision 16 |
| 90 | failing.md | No `#[role]` for `Below`, `make_signal`, `set_signal` | decision 17 |
| 91 | failing.md | LUS2016 for "no statement stands" | built: `7af6a461a` |
| 92 | failing.md | A public read that writes its events | not checked: `tests/loops/server_read.lus` is kept out for its budget |
| 93 | failing.md | The externals added have no lemma in `model/` | not checked: of `model/`, not of the compiler |
| 94 | failing.md | The other failing programs (`nothing_fixes`, `self_under_a_stuck_match`, `unapplied_with_a_proposition`, `meetings/quotients`, `trace_at_an_exit`, `field_address_after_the_tag`, `padding_read`, the `q_hole` cast, `measure_with_a_part_left_out`, the classes of the library) | defects: each is a defect in a form the compiler reads, an error and not a case missing, and stays on `failing.md`; each of `tests/` still fails at this tip |
| 95 | coverage.rs | `rules_have_programs`: 4 rules of `compilation.md` | piece 13 |
| 96 | coverage.rs | `sections_have_refusals`: 29 pairs a program refuses | decision 20 |
| 97 | coverage.rs | `sections_have_refusals`: tokens.md LUS4005 | row 6.1 |
| 98 | rules.md | `syntax.md#application/holes` and `what-is-left-out`, two coverages of one question | built with item 63 |

Tally, one outcome per item:

| Outcome | Items | Count |
|---|---|---|
| built | 2, 3, 4, 7, 26, 27, 28, 57, 58, 59, 62, 63, 64, 65, 68, 71, 72, 73, 74, 91, 98 | 21 |
| holds | 5, 35, 38, 50, 61 | 5 |
| row or piece | 1, 12, 18, 19, 20, 31, 32, 34, 36, 37, 53, 54, 55, 56, 60, 67, 69, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 95, 97 | 32, onto 31 rows (34 and 83 are row 2.1, 37 and 88 row 4.1, 87 and 97 row 6.1, 69 and 95 piece 13) |
| decision | 6, 9, 10, 14, 15, 16, 17, 22, 23, 29, 42, 43, 44, 45, 46, 48, 49, 52, 81, 89, 90, 96 | 22, onto 21 decisions (52 and 90 are decision 17) |
| not checked | 13, 21, 24, 25, 33, 47, 66, 92, 93 | 9 |
| structure | 8, 11, 30, 39, 40, 41, 70 | 7 |
| in the batches | 51 | 1 |
| defects on `failing.md` | 94 | 1 |

## What this session did not get to

- The 207 rules not read case by case: they are the unknown part of this
  list, in the five batches above. The rows here are only of rules read,
  of the compiler's own list of what it lacks, and of failing programs.
- Rows 1.3, 1.4 and 1.5 have no program: two tries each found none.
- The cases A and B mark "not probed" (189 cases): no program was run for
  them in this session either.
- The programs of `tests/` named in a row were checked with `luminus
  check` alone, not by the net of programs, and no test of meetings was
  run.
- `library/` and `examples/` were not checked whole, but for
  `library/mutex.lus`.
- The counts of cases by where their program is come from the probe
  column of each table, read by a script: a row that names `tests` with no
  file counts as a program of `tests/`.
