# values.md against the compiler, as the text stands at `9b54ade`

The rows are the rules of `language/values.md` at the head of `main` that
the compiler does not build whole. A rule the rewrite left as it was keeps
its state and evidence from `map.md`. A rule that changed or is new was
judged again, by reading and by a program run with the same binary.

**How to run.** The programs are in `p2/`, each marked as `tests/CLAUDE.md`
says. Run `./marks.sh p2/FILE.lus` in this folder. It checks the program
with the root `std` at `std/` (`tests/std` with `prelude.lus` and
`fixed_integers.lus` of `library/`), then compares the errors with the
marks. A program passes when the rule is built. Every program below fails
today.

| Rule | State | What is missing | Program | Mechanism |
|---|---|---|---|---|
| Literals: each form of literal reads the library through a role | none | The compiler finds `Natural`, `List`, `Pointer`, `Content` and the rest by name. `#[role(…)]` is LUS1014. | Declarations: `#[role(Natural)]`, `#[role(Integer)]`, `#[role(List)]`, `#[role(Pointer)]`, `#[role(Content)]` in `std` | 1.1 |
| Literals, **Numbers**: `0x` followed by hexadecimal digits and `_` | none | The lexer reads digits only: `0x4000_1000` is LUS0001. | `p2/hex_literal.lus` | own |
| Literals: at a type whose sign or width is a key, the fit is a hole decided at the definition by cases; one immediate per copy | none | No literal at a keyed sign or width is read: LUS9003 "not read yet". | `p2/literal_keyed_width.lus` | 1.7 |
| Literals: any contradiction in scope decides the fit, so a literal where no value reaches is no error | none | The fit is checked directly, not as a hole: LUS2015 under `no: Empty`. | `p2/literal_contradiction.lus` | 1.7 |
| Literals: where nothing runs, an untyped literal is a `Natural`, in a comparison too | part | The `Natural` default holds outside a comparison. `match 1 < 2` in a `ghost` function is LUS2002. | `p2/literal_comparison_nothing_runs.lus` | own |
| Literals, **Floats**: at `Float(precision)` with the precision a key, one literal per value of the key | none | LUS9003 "does not read a float at a precision that is a key yet". | `p2/float_keyed_precision.lus` | 1.7 |
| Literals, **Strings**: the bytes the program wrote, then one zero the lowering adds; erased, the bytes with no zero; `Frozen` for any bytes | part | The checker appends the zero to the bytes itself (`literals.rs`, `string`), so `text_of` gets the zero. The address, `Text` and `Frozen` work. | Declaration: `text_of` and `text_frozen` of `memory.lus` over the bytes as written (decisions 2.2). The bytes are not visible to a test. | own |
| Literals, **Lists and arrays**: `[a, b, c]` and `[e; n]` at a `Vector`; `[0; 4]` is the vector `[0, 0, 0, 0]` | none | `literals.rs`: "a vector … not read yet". | Declaration: `simd.lus` readable. It imports `Aligned` from `library/memory.lus`, which does not check. | own |
| Literals, **`Natural`**: conversion and decided arithmetic read the operations the prelude declares | none | Read by name (`Computed`, `Interpreted`). The decisions add that `Equal(a + b, b + a)` at `Integer` is LUS2001 today (`s1 f3`). | Declarations: `#[role(…)]` on each operation of `Natural` and `Integer` | 1.7 |
| Operators: `==` and `!=` where code runs, at a type outside the instructions, are LUS2016, whose fix writes `instance.decide(a, b)` | part | Refused with LUS2001 ("a type that has no order") and no fix. | `p2/equal_outside_table.lus` | 1.6 |
| Operators: an operator at a type whose instance is a call is LUS2016, whose fix writes the call | none | `#[instance]` is LUS1014, so a program's type has no instance. `+` is LUS2001 ("takes two numbers"). | `p2/operator_own_instance.lus` | 1.6 |
| Operators, **Propositions over numbers**: where nothing runs, arguments that meet in one open binder meet by the rule of numbers, whichever comes first | part | The first argument fixes the binder: `pick(n, c)` checks, `pick(c, n)` is LUS2001, and a signed word after a `Natural` is LUS2001. | `p2/meet_open_binder.lus` | own |
| Operators, **Deciding a proposition**: `decide(P)` gives the decision the table gives for the head of `P` | none | `decide` is no form: LUS1004 at every use. | `p2/decide.lus` | 1.6 |
| Operators, **Deciding a proposition**: a proposition that reaches no decision is LUS2001 | none | Never reached, since `decide` is LUS1004. | `p2/decide.lus:13` | 1.6 |
| Operators: `Not(Not(Q))` in scope is read as `Q` | part | Holds at `Natural`, at `Integer`, and for the views of words. `Equal(a, b)` of two words from the `.No` of `a != b` is LUS3002. | `p2/not_not_word.lus` | own |
| `loop`, **Written variables**: written at any depth, inner loops included | part | An outer written variable with no address, written in an inner loop, crashes the compiler: exit 101, index out of bounds at `evaluate.rs:1467`. | `p2/inner_loop_write.lus` | own |
| `loop`, **Written variables**: a telescope, where a type that names another written variable reads its current value | none | The type stays as it was at the entry: LUS2001. | `p2/loop_telescope.lus` | own |
| `loop`, **Invariants**: a token invariant is found by the search at the entry and at each call | none | The outer token is not taken at the entry. Both stay in scope, and every request in the body is LUS4020. | `p2/token_invariant.lus` | 1.10 |
| `loop`, **Calls**: LUS2027 where `name.break(e)` does not fit | part | LUS2012 holds. A statement loop that breaks with a value is accepted. | `p2/break_value_in_statement.lus` | own |
| `loop`, **Where a call stands**: a `match` that holds a call, inside an expression, is bound in front of its statement | none | LUS5006 refuses it, a code the text no longer has. | `p2/call_in_expression.lus` | own |
| `loop`, **Where a call stands**: a call inside a lambda is LUS5002 | part | LUS9003 "the checker wrote a term its own rules refuse". LUS5002 holds at the other places. | `p2/call_in_lambda.lus` | own |
| `loop`, **Where a call stands**: a loop's name is no value, and `break` is its only field (LUS2011) | part | `again.other()` is LUS5002. `g = again` is LUS1004. | `p2/loop_name_value.lus` | own |
| `loop`, **Where nothing runs**: `name()` stands anywhere and comes back | none | LUS5002 even in a `ghost` function. | `p2/loop_comes_back.lus` | own |
| `loop`, **The carried type**: the entry, each call and each exit are one meeting | none | A token is carried only at its type at the entry. The token `note` gives back at a new type is taken as spent: LUS4001. | `p2/loop_tally.lus` | 1.10 |
| `loop`, **The carried type**: an opened part is an erased invariant with no name | none | No part is opened. | `p2/loop_tally.lus` | 1.10 |
| `loop`, **The carried type**: an opened part follows a written variable of its value at the entry | none | No part is opened. | `p2/loop_tally.lus` | 1.10 |
| `loop`, **The carried type**: the body is read once with the opened parts as unknowns, in any order of the calls | none | No part is opened. | `p2/loop_tally.lus` | 1.10 |
| `loop`, **The carried type**: an index a former declares a log is carried by the log rule; the `Effects` is no exception | none | No log is read. `#[log(…)]` is LUS1014, and `effects.lus` does not check. | Declaration: `#[log(done, append, front, …)]` on `Effects` | 1.10 |
| `loop`, **What is written**: the `fill` example | part | Refused at its result type: `Access(buffer, [value; n])` is LUS2001, though `memory.md` reads a `T` where a `Content(T)` is expected as its `.Initialized`. The example's import line is also wrong (see the defects). | `p2/fill.lus` | own |
| `loop`, **How it ends**: every definition that calls itself, a top-level one included, is accepted by a list or an inferred measure | part | The measure is inferred for loops and functions in a body only. A top-level definition is LUS5001. | `p2/top_level_measure.lus` | 1.18 |
| `loop`, **How it ends**, Inferred measure: `b - a` of each test `a < b` with a side that leaves | part | No candidate when the bound is a literal (`j < 10`), when the side leaves by `name.break()`, or when the variable was bound to an untyped literal. | `p2/measure_candidates.lus` | 1.18 |
| `loop`, **How it ends**: in a cycle each member has a measure, all into one order | none | A cycle of forward declarations is LUS5001. | `p2/measure_cycle.lus` | 1.18 |
| `loop`, **How it ends**, Turns that wait | none | No signal, no `Obligations`, no measure for a turn that waits. | Declarations: `#[role(Obligations)]`, `Signal`, `Below`, `make_signal`, `set_signal`, and the role "the signals a loop waits on" | 1.14 |
| `loop`, **How it ends**: the loop names the signals it may wait on as an erased invariant of that role | none | As above. | As above | 1.14 |
| `loop`, **How it ends**, A server loop: observable events, or the pair of events left and turns left | none | No observable event is read. The polling example's own measure is an ordinary inferred measure, and works. | Declarations: `#[role(Observable)]` and `#[role(Effects)]`, with `effects.lus` readable | 1.14 |
| `loop`, **How it ends**: a definition with an inferred measure unfolds where its measure is closed | part | It computes at `Natural`. A loop that runs an operator of the machine on a word each turn never computes, under `constant` or in a proof. | `p2/measured_word_loop_computes.lus` | 1.18 |
| `loop`, **How it ends**: a written fuel, a written variable bound to the accessibility of the measure | none | Refused because the telescope is missing: LUS2001 at the write of `fuel`. | `p2/written_fuel.lus` | own |
| `loop`, **How it ends**: a call from inside an inner loop knows what that loop's invariants state | part | Read the same, but an inner loop that writes an outer written variable crashes first. | `p2/inner_loop_write.lus` | own |
| Constants and keys, **Value forms**: a vector literal of closed items is one constant vector | none | The compiler reads no vector. | Declaration: `simd.lus` readable | own |
| Constants and keys, **Value forms**: a string | part | A string in code works. A top-level `Pointer(Text)` given a string is LUS2029 (`text_address` has no equation). | `p2/string_top_level.lus` | own |
| Constants and keys, **Value forms**: the address of a field, or of an element at a closed index, of a constant | none | LUS9003 "does not read an index after a field or a call yet", for the field and for the element. | `p2/const_field_address.lus`, `p2/const_index.lus:7` | 1.11 |
| Constants and keys, **The address of a constant**: an element `table[i]` read in place, owing `i < n` | none | LUS9003, as above. | `p2/const_index.lus:4-5` | 1.11 |
| Constants and keys, **The address of a constant**: a `constant Pointer(T)` in a table of addresses | none | LUS9003, as above. | `p2/const_index.lus:9` | 1.11 |
| Constants and keys, **What is closed**: a name a pattern binds out of a closed value is closed | part | A `match` on a key works. A binding pattern out of a key leaves names "stuck at `a`, a variable that is no key" (LUS2029). | `p2/const_pattern_of_key.lus` | own |
| Constants and keys, **Computing**: LUS2029 names the head that stopped it | part | The code is right, but the message is always "a call that does not unfold". A test reads no message, so this needs a check by eye. | `p/const_computing.lus` (read the messages) | own |
| Constants and keys, **Computing**: LUS2029 is the one error; the hole of the operation is not reported | part | A sum that does not fit under `constant` is LUS3001 and no LUS2029. | `p2/const_stuck_one_error.lus` | own |
| Constants and keys, **Keys**: a proof a keyed term owes is a hole decided at the definition, by cases where the key's type is finite | none | The same gap as the keyed literal. | `p2/literal_keyed_width.lus` | 1.7 |
| Constants and keys, **Keys**: a key's argument stuck only at keys is computed in each copy, LUS2029 at a copy where it stays stuck | none | No copy is checked: `per_copy(.No)` is accepted. | `p2/key_per_copy.lus` | own |
| Constants and keys, **Chosen at compile time**: a binder in the program of a type that holds a function type with a key, at any depth, is LUS2018 | part | Only a result is refused. A binder, and one inside a tuple, are accepted. | `p2/key_function_type.lus` | own |
| Constants and keys: in a cycle, an instance argument that grows from a binder it reaches again is LUS6004 | none | No code raises LUS6004. `g(T = Pair(T, T))` is accepted, and `f(n = n + 1)` is LUS2029. | `p2/key_cycle.lus:5`, `:10` | own |
| Constants and keys: a function a block binds that calls itself is a cycle of one | none | No LUS6004. The local keyed function's self-call with a grown key gives LUS2034, a code that does not apply. | `p2/key_cycle.lus:19` | own |
| Constants and keys, **The checker's memory**: a cell read through a view, `retype`, `bytes_of`, pieces, `number(n)`, `freeze_bytes` | none | The moves over bytes are not read (`tests/CLAUDE.md`: left out of `tests/std/bytes.lus`). | Declarations: the moves of `bytes.lus` (`bytes_of` to `freeze_bytes`), readable | own |
| Constants and keys, **Functions the checker runs**: a call stands on a path the checker decides (LUS2034) | none | A call in a branch on a value of the program is accepted. | `p2/checker_function_branch.lus` | own |
| Constants and keys, **Functions the checker runs**: a local one names no local of the scope (LUS2018) | none | Accepted. | `p2/checker_function_local.lus` | own |
| Constants and keys, **`memory.static`** plays the role of the static cell | none | `static` is not in `tests/std/memory.lus`, no code names it, and `library/memory.lus` does not check. | Declaration: `#[role(static)]` on `static` of `memory.lus` | 1.1 |
| Constants and keys, **What the checker evaluates**: `checked_convert` on literals gives `.Some` or `.None` | none | Stuck: LUS2029. | `p2/checked_convert_literal.lus` | own |
| Constants and keys, **What the checker evaluates**: everything else reduces as erased code does | part | A loop on words does not reduce (the row of the measured loop above). | `p2/measured_word_loop_computes.lus` | own |

## Count

202 rules: 145 whole, 20 part, 37 none.

## Defects to fix first

- **A crash.** `p2/inner_loop_write.lus`: an inner loop writes an outer
  written variable that has no address. Exit 101, index out of bounds at
  `luminus_kernel/src/rules/evaluate.rs:1467`.
- **LUS9003 the compiler gives of itself.**
  - `p2/call_in_lambda.lus:6`: "the checker wrote a term its own rules
    refuse", where the text says LUS5002.
  - `p2/literal_keyed_width.lus`, `p2/float_keyed_precision.lus`,
    `p2/const_index.lus`, `p2/const_field_address.lus`: "not read yet" as
    LUS9003. Under 1.17 a form not built is LUS9004 until it is built.
- **Programs the compiler accepts and the text refuses.**
  - `p2/break_value_in_statement.lus:5`: LUS2027 due.
  - `p2/checker_function_branch.lus:7`: LUS2034 due.
  - `p2/checker_function_local.lus:8`: LUS2018 due.
  - `p2/key_function_type.lus:3`, `:4`: LUS2018 due.
  - `p2/key_per_copy.lus:9`: LUS2029 due.
  - `p2/key_cycle.lus:10`: LUS6004 due for `g(T = Pair(T, T))`.
- **Wrong codes**, refused for the wrong reason:
  - `p2/key_cycle.lus:18`: LUS2034 on a local function with a key;
  - `p2/const_stuck_one_error.lus:3`: LUS3001 for LUS2029;
  - `p2/loop_name_value.lus`: LUS5002 and LUS1004 for LUS2011.
- **An example of the text the rules refuse.** `values.md`, What is
  written, opens the `fill` example with `(Pointer, Access, Content) =
  std.memory;`. `Content` is a name of the prelude, and `std.memory` has
  none: LUS2011. The line should be `(Pointer, Access) = std.memory;`.
  `p2/fill.lus` has it fixed and still fails, at its result type (the
  `fill` row above).
