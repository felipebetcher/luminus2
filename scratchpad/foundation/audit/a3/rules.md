# The rules of values.md, judged

The units are the 136 rows of `map.md`, in the same words. Below is one row
for each rule that is not `keep`, then the count of each kind, then the
proposals ordered by how much they remove or merge. Programs named `p/…`
are in this folder; run them with `./run.sh`.

## The rules that are not keep

| Rule | Kind | What to do instead | Argument | How sure |
|---|---|---|---|---|
| Literals, a literal at a type whose sign or width is a key stands as a `match` on the key and must fit every type the keys give | special case | One rule: a literal at an integer type owes that it fits, `range_low(sign, width) <= n < range_high(sign, width)`. This is a hole of Decided arithmetic, with LUS2015 as its error. Where the sign or width is a key, the hole and the immediate are per copy (see the keys row below). | Today three bullets state one fact: does not fit (LUS2015), keyed sign or width, refuted hypotheses. `convert` already owes its fit this way ("holes of Decided arithmetic"). As a hole, the refuted case needs no words: a hole is decided where the hypotheses are contradictory. Lean elaborates `OfNat` per type and has no fit check; Ada/SPARK proves a range check as a verification condition, which is this rule. | medium |
| Literals, where the hypotheses in scope refute themselves, a literal that does not fit is no error | special case | Covered by the hole above. | `fits: 300 < power_of_two(bits(width))` decides the hole, and `no: Empty` decides any hole. No separate `match` with no branch is needed in the text. | medium |
| Literals, no unary minus: "the negation of `x` is `0 - x`" | unclear | Say "the negation of a number `x` is `0 - x`". For a float it is `negation(x)` of `floats.lus`, which memory.md already lists. | For floats the sentence is false. Under IEEE 754, `0.0 - 0.0` is `+0.0` while the negation of `+0.0` is `-0.0` (IEEE 754-2019 §6.3, §5.5.1). values.md says `-0.0` "has the sign bit set", so the difference is observable through `bits_of`. | high |
| Literals, **Integers**: `FixedInteger` is injective | duplicate | Keep it in proofs.md, Equal types ("`Pointer`, `Array` and `FixedInteger` are injective: unification takes them apart"). values.md links there. | Same statement, and proofs.md says what it buys. | high |
| Literals, **Integers**: the laws `integer_natural`, `integer_range_*`, `integer_injective`, the two proved ones | by name | Move to `library/fixed_integers.lus` and library.md. | These are declarations of the library, not rules of the compiler. Nothing in the compiler reads them by name. | high |
| Literals, **The operations**: the table of externals, each declared once with sign and width as keys | by name | Library description: move it to `fixed_integers.lus`. The language keeps only what an operator is (proposal A). | The table names 37 externals of one file. The compiler needs only the instance of each trait at the integer types, which the library declares (`addition_of_fixed_integer` and the others). | high |
| Literals, **The operations**: what an operation owes is a former that matches on the sign; a binder whose branch is `Unit` is left out | by name | Library description. The `Unit`-left-out rule is syntax.md Application's, already linked. | The formers `Is`, `Fits`, `Under`… are definitions of `fixed_integers.lus`. Their table restates their bodies. | high |
| Literals, **The operations**: the equations of the operations called by name, and the owed carry | by name | Library description. | Each equation is the result type of an external. The library file states it once. | high |
| Literals, **Conversions**: `convert` finds its target, keeps the value, owes it fits | by name | Library description. Keep "no value of one integer type stands where another is expected", a rule of the language. | `convert` is an ordinary external with keys and `= _` holes. Every part of the paragraph follows from its signature and the general rules. | high |
| Literals, **Conversions**: `checked_convert` and `wrapping_convert` | by name | Library description. | Same argument. | high |
| Literals, **Floats**: at `Float(precision)` with the precision a key, one literal for each value of the key | special case | Merge with the keyed integer literal: a literal at a type stuck on a key is computed in each copy of the key. | Both are the same per-copy reading of a value form. Today there are two sentences and two unbuilt paths in the compiler (both LUS9003). | medium |
| Literals, **Floats**: "a number right after `.` is never a fraction: `pair.0.1` is a path" | unclear | Either drop the example and keep "a number right after `.` is never a fraction", or add positional fields. | syntax.md, Tuple types: a tuple "not of class `ghost` writes its fields by name, one of class `ghost` by position", and no field is named by a number. So `pair.0.1` names fields that cannot exist. The compiler refuses it (LUS0001, p/number_after_dot.lus). | high |
| Literals, **Lists and arrays**: the checker keeps `replicate(n, e)` as a call; `length`, `content_at` and repeat equality are one step; `[0; 100000]` costs what `[0; 4]` does | how, not what | Move it to the module of the kernel that will hold it, as a statement of cost. | No program can observe it except through a budget, and errors.md says no answer depends on a budget. As a goal of cost it is right (the project's principle "the cost follows what is written"), but a cost belongs at the top of its module. | high |
| Literals, **`.Uninitialized`** is never a value (LUS2024) | duplicate | Keep it in memory.md, Cells and paths (line 45: "stands in types, in `[.Uninitialized; n]` and for a field written into a cell, never as a value"). | Same sentence, and memory.md owns `Content`. | high |
| Literals, **`Natural`**: declared with `Zero` and `Successor`, closed values in binary, the table of its functions | by name | Keep "`Natural` is a type of the prelude with `.Zero` and `.Successor`". Move the table of functions to the prelude. Binary storage is how (next row). | The table describes the prelude. | high |
| Literals, **`Natural`**: on closed values each function computes in binary in one step | how, not what | Kernel module doc (`numbers.rs` already states it). Keep the sentence on reduction: "a call of an order stays the call until it is computed, so Decided arithmetic reads it by its head". That one is observable: it fixes what a hole sees. | Binary storage cannot be observed: a closed `Natural` converts with its tower of `.Successor` either way. | high |
| Literals, **`Natural`**: `ones`… are stuck on an `n` that is not closed; the three lemmas bound them | by name | Library description. | Being stuck on a non-closed argument is what any definition by recursion does. The lemmas are prelude declarations. | high |
| Literals, **`Integer`**: two constructors, one spelling, its functions | by name | Keep the two constructors and the one spelling. Move the table to the prelude. | Same as `Natural`. | high |
| Literals, **What the checker treats specially**: the listed definitions; a local definition of one of those names is just another function | by name | Name no definition. A library definition declared as the builtin of an operation, by an attribute, and checked against that operation's equations, computes in binary. The kernel already checks those equations (`numbers.rs`, `stated_computed`: "a block states which of its members is which function… checks… the equations that define the function"). | The list ties the kernel to 30 names in three files. The sentence on local definitions exists only because of the names. Agda binds `NATPLUS` and the others by a `BUILTIN` pragma and checks the equations (`Agda/TypeChecking/Rules/Builtin.hs`). Lean's kernel takes `Nat.add` by name, which is what this proposal avoids. | high |
| Operators, anywhere else the machine's, on the eight integer types, two float types, and `==`/`!=` on addresses: "sugar for an external" | by name | Proposal A: an operator of arithmetic is the operation of the trait instance that the table gives at the type of its operands. | The library already declares `Addition`… with `Owes`, and an instance at every number of the table (tokens.md, The table). values.md names the externals instead. Rust's `a + b` is `Add::add(a, b)` with primitive impls; Lean's is `HAdd.hAdd`. | medium-high |
| Operators, **Integers**: what each operator owes (`Fits`/`Under`, `NotZero`, `Divides`) | by name | It is the `Owes` field of the instance. tokens.md already says "each instance owes what its operator owes". | Two places now state what `+` owes at a word: this table and the instance in the library. They would drift. | medium-high |
| Operators, **Integers**: "a comparison says nothing of its operands: two literals there are LUS2002" | unclear | Where nothing runs, the operands are `Natural`, as Literals says. LUS2002 stays where code runs. | Literals: "Where nothing runs, a literal that nothing gives a type is a `Natural`". Operators: "two literals there are LUS2002". In a `ghost` function, `match 1 < 2 { … }` meets both. The compiler takes the second (p/rule_literal_decision.lus: LUS2002). The first is the general rule, and the second buys nothing where no width is chosen. | high on the contradiction, medium on the fix |
| Operators, **Floats**: `+ - * /` and the comparisons are the externals of `floats.lus` | by name | Proposal A. Keep the meaning that is not in an instance: NaN comparisons, `%` has no float instance, two roundings for `a * b + c`. | `addition_of_float` and the others exist in `floats.lus`. With A, "`%` on a float is a type error" follows from the table having no `Remainder` at floats. | medium-high |
| Operators, **Propositions**: the table of rows per pair of operands | special case | Keep the general sentence: "`a < b` is `Less(a, b)` at the `Order` the table gives, elaborated to the definition the instance holds there". Keep the rows for floats (`Before`) and addresses, which have no `Order`. Drop the rest. | The rows for words, `Natural`, `Integer` and parts are what that sentence gives at each instance. | high |
| Operators, **Deciding a proposition**: the table of rows `decide(P)` reads | by name | One rule: a comparison where no sort is expected is `decide` of its proposition, and `decide(P)` is the decision that the table of instances gives for the head of `P`. This is `decide` of `DecidableEquality`/`DecidableOrder` at the words, and a declared decision at `Natural`, `Integer` and `Part`. `decide_not` stays for `Not(Q)`. | Operators already says "anywhere else it decides it" with the same externals. The decide table lists them again, so the same choice is written twice. Lean's `decide p` uses the `Decidable p` instance. | medium |
| Operators, **Deciding a proposition**: each entry is an external at the machine's numbers, a ghost function at `Natural`, `Integer`, `Part` | by name | Part of the row above. | Same. | medium |
| Operators, **Parts and rationals**: the externals of `memory.lus` and `rationals.lus` | by name | Proposal A. Keep "a part has no `-` and no `%`" (no instance) and "`/` stays the quotient of integers at `Natural`, `Integer` and the words". | `addition_of_part`, `addition_of_rational` exist. | medium-high |
| Operators, **Numbers**: the operators of `Natural`/`Integer` are `natural_sum`… of the prelude | by name | Proposal A. Keep "erased", and "`-` on `Natural` owes `b <= a`, kept in the term", which is the `Owes` of `subtraction_of_natural`. | `addition_of_natural` exists. Its body is `a + b`, which is circular unless the operator at `Natural` is the builtin of proposal C, as it would be. | medium |
| Operators, **The equation of an operator**: a tuple pattern names the result and the equation; `minimum`/`maximum` give `(minimum, same)` | special case | It follows from two rules: an operator is a call whose result is a tuple, and a tuple pattern names the fields of any call. The `minimum` sentence duplicates tokens.md ("`minimum` at an integer type is one `min` instruction, whose equation a tuple pattern names"). | No new rule; the field names are those of the result type. | high |
| `loop`, **Written variables**: one bound to an untyped literal takes its type from its uses in the body too | special case | Drop it. Literals already says "a literal whose type is an unknown waits for the end of its definition", and the loop body is in that definition. | Same rule. The extra sentence suggests the loop is special. | high |
| `loop`, **Invariants**: an invariant that runs is LUS2022, a hidden argument | special case | Link to syntax.md, Application: "on a binder that runs it is LUS2022, since it would be a hidden argument". An invariant is a binder found as `= _` is. | Same code, same reason. | high |
| `loop`, **Where a call stands**: a `match`, block or loop holding a call inside an expression is LUS5006, "it would run before the parts of the expression written before it" | unclear | Drop LUS5006. syntax.md's binding in front already gives the order. | syntax.md, Blocks: "A block, `match` or `loop` inside an expression that … holds a call of a loop is bound in front of its statement in the same way, in the order the statement runs: the parts of the statement written before it are bound before it". So the program LUS5006 refuses has a fixed order under syntax.md: `wrapped = wrap(match m { .None { again.break(m) } .More(less) { less } });` is `t = match m {…}; wrapped = wrap(t);`. LUS5006 buys nothing. A call inside a lambda (LUS5002) also duplicates syntax.md, Functions ("A call of a loop's name inside a lambda that runs is LUS5002"). | high on the contradiction, medium on dropping the code |
| `loop`, **Jumps**: every call of a loop in code that runs is a jump (Maurer et al.) | duplicate | Keep it in compilation.md, Control ("a call of its name jumps to the top"). values.md keeps only that a call of a loop never grows the stack. | That guarantee is observable (a long loop does not overflow). R7RS makes proper tail calls part of the meaning for the same reason. How join points achieve it is compilation. | medium |
| `loop`, **The `Effects`**: the invariant `Effects(append(did, t))`, with `append_is_associative` | by name | A property a token former declares: its index is a log that only grows by `append`. The loop then carries `F(append(did, t))` for any such former. | The text itself says opening loses `t` for `Effects`. The same loss hits any user token that records a history: the `Tally(count, items)` example of the same section loses its relation to the entry list. One declared property serves both; the name serves one. Iris and Viper state such logs as a ghost "monotone" resource, a property and not a name. | medium |
| `loop`, **The carried type**, **Rounds** and **What it costs**: at most `1 + N·(V + 2)` rounds | how, not what | Keep "the order in which calls are met changes nothing" and "the rounds end when none opens a part", which fix the answer. Move the bound to `loops.rs`. | A count of rounds cannot be observed except through a budget. | high |
| `loop`, **How it ends**: a definition of the top level, alone or in a cycle, has no inferred measure; it is LUS5001 | no gain | Infer a measure for a top-level definition alone, as for a function in a body. Keep the restriction for cycles of forward declarations, whose bodies are statements apart. It also duplicates syntax.md, Termination (line 1204). | p/rule_top_level_measure.lus: `top_halves` is LUS5001, and the same body as a local function is accepted. The workaround is mechanical, so the restriction buys nothing. The cost given ("would have to be written as such a join point whether it needs one or not") is what `measure.rs` already pays at no cost: "where a list goes down, `m` is `0`", and nothing unfolds differently. Lean infers `termination_by` measures for top-level `def`s (GuessLex), so the program is sound. | medium |
| `loop`, **The translation**: `name#fuel`, an order as `Lexicographic` with `lexicographic_accessible` and `natural_first_pairs_are_accessible`, join points | how, not what | Keep "a loop is the function over its written variables, carried values and invariants, applied at the entry, whose result binds the written variables", which is the meaning. Keep "the body takes the fuel apart first", which fixes when a call unfolds. Move the lemma names and the join points to `measure.rs` and compilation.md. | Which lemma builds the fuel cannot be observed: two fuels of one measure are one proof of one proposition, and proofs convert. | medium |
| `loop`, **The translation**: "in a cycle, each member `name` has a function with fuel, `name#fuel`" | unclear | Drop it, or say which cycles have an inferred measure. | Forward declarations are top level only (syntax.md: "a forward declaration (top level only)"), and "A definition of the top level, alone or in a cycle of forward declarations, has no inferred measure". So no cycle has a `name#fuel`, and the bullet describes nothing. | high |
| Constants and keys, **Value forms**: a vector constant is `splat(…).v` and `insert(…)` of integer literals | how, not what | Keep "a vector literal of closed items is a value form, one constant vector in code that runs". The terms it is written as belong in memory.md or the module. | Two spellings of one vector convert, so no program sees which is chosen. | medium |
| Constants and keys, **Value forms**: two lambdas of one source lambda are one value when their captures are one; bodies not compared | how, not what | Move it to compilation.md, Instances, as when two copies of a definition are one. | theory.md's equality of functions is pointwise (Equality, function-type row), and conversion compares bodies (`convert.rs`, `compare_functions`). This sentence only says how many copies the backend makes. The follow-up ("a call … whose value holds a lambda whose body runs an action, is its own value form") is hard to read: what would settle it is one program whose acceptance depends on it. | low |
| Constants and keys, **Computing**: budgets of steps, nesting, depth and cells; LUS9005; what a step is; the checker and the kernel count the same steps | duplicate | Keep the list of budgets in errors.md, which already names "the steps of a `constant`, the cells of the checker's memory". What a step is, and that the kernel counts the same, is how: it goes to `constant.rs`. | errors.md: "No number of a budget is of the language", so the unit of a step is not either. | high |
| Constants and keys, **In code that runs** a value of `constant T` is materialized (an immediate, a code address, a table copied at each mention…) | how, not what | Keep LUS2035 (no token, no checker address reaches the program), which refuses programs. Move the representation to compilation.md. | The representation cannot be observed in the language. Its cost belongs to compilation.md, which already says what a `match` on a key compiles to. | medium |
| Constants and keys, **Keys**: a code address given to a key runs no action where its type takes and gives nothing used once, else LUS4021 | special case | One rule in theory.md, rule 6: a binder through which a call is a term (a key, or a binder its function's type calls through) is given only what may stand in a type, else LUS4021. | theory.md rule 6 already says it of binders the type calls through ("An action, a function value not known or one that may not end is LUS4021"). Both rest on the same fact: the call is a term. | medium-high |
| Constants and keys, compiled once per value; a `match` on a key compiles to the branch taken | duplicate | Keep it in compilation.md, Instances and Control ("A generic definition is compiled once per instance"; "A `match` on a key … is its branch"). | Same statements. | high |
| Constants and keys, a `constant` or key argument stuck only at keys is computed in each copy, LUS2029 at a copy where it stays stuck | unclear | Choose one policy for keyed values. Either check at the definition over every value the key's type has where it is finite, as the literal rule does, or check per copy reached from `main` everywhere. | Literals: "has to fit each integer type the keys can give (LUS2015 at the first that it does not)", which checks every value the key could take. Keys: "LUS2029 at a copy where it stays stuck", which checks only copies that exist. Per copy, a library that checks alone may fail in a user's program, as C++ templates and Zig `comptime` do. Rust checks generics once at the definition. The project's "what is finished does not change" argues for the first. What would settle it: whether a key of an infinite type (a `u64` key) must be allowed to be stuck on some values, which only per copy permits. | medium |
| Constants and keys, **Chosen at compile time**: the function made of a body with an inferred measure passes its binders on unchanged (LUS6004) | special case | Read a local function that calls itself as a cycle of one, and apply the cycle rule of LUS6004 to it. | The cycle rule already refuses an instance binder that grows from itself. A self-calling local function with a key is such a cycle. The join point of an inferred measure is a translation that must pass its binders unchanged by construction, so stating it as a rule of the program is how. | medium |
| Constants and keys, **`memory.static`**: only as the whole value of a top-level definition, elsewhere LUS2029 "stuck at `static`" | by name | A declaration form for a static cell, as Rust's `static` and C's file-scope objects, or an attribute on the definition. LUS2029 elsewhere then follows from `static` being an external with no equation. Also duplicates syntax.md, The top level (line 280). | The checker recognizes one function of the library by its name and position. A form of the language says the same with no name, and gives a placement error its own words instead of "stuck". | low-medium |
| Constants and keys, **What the checker evaluates**: a `match` on a proof of a one-constructor `ghost` type takes its branch whether the proof reduces or not | duplicate | Keep it in theory.md, Rules, rule 5 (already linked). Keep the consequence "a loop turns as its test says, never as its fuel unfolds". | Same rule. | high |
| Constants and keys, **What the checker evaluates**: floats on literals, `from_integer`, `bits_of` | special case | One rule with the first bullet: a declared function whose result's equation fixes a closed number of it, by `natural`, `integer` or `bits_of`, reduces to the literal of that number. | `floats.rs` already reads it so ("as the result of a fixed integer is named by its number"). | low |

## What is missing

- **`==` and `!=` where code runs on a type outside the table.** values.md
  never says it, except as "a proposition that reaches no entry is
  LUS2001", reached through `decide`. The compiler says "a type that has no
  order" (p/rule_equal_runs.lus). A program that holds a
  `DecidableEquality(T)` instance, by key or argument, cannot use the
  operator with it, only `instance.decide(a, b)`. State the refusal and its
  code. Then decide whether an instance the program gives may be used. That
  is no hidden call, so the reason "an operator is never a hidden call"
  does not apply to it. Low on the widening, high that the text needs the
  sentence.
- **Float negation.** With no unary minus, the text must name
  `negation(x)` for floats (the unary-minus row above).
- **Which recursions get an inferred measure.** The text implies
  "a function written in a body that calls itself, by `self` or its
  label". Mutual recursion between local functions is neither allowed nor
  refused anywhere: forward declarations are top level only.
- **The order of operands when one jumps.** Once LUS5006 goes, values.md
  should link syntax.md's "bound in front … in the order the statement
  runs" from `loop`, Where a call stands.

## Count

| Kind | Rows |
|---|---|
| keep | 87 |
| by name | 19 |
| special case | 10 |
| how, not what | 7 |
| duplicate | 6 |
| unclear | 6 |
| no gain | 1 |
| total | 136 |

## Proposals, the largest first

1. **An operator is the operation of the instance the table gives**
   (merges about 11 rows of Operators, Literals and tokens.md's table).
   - `+ - * / %` are `sum`… of the `Addition`… instance at the operands'
     type. The comparisons are `Less`/`LessOrEqual` of its `Order`. Where no
     sort is expected, a comparison is `decide` of its proposition.
   - To keep the equation an operator leaves, each trait of arithmetic gains
     an erased field for the equation of its result,
     `Gives: function (a: T, b: T, r: T) -> ghost Type = function (a, b, r) { Unit }`,
     and its operation gives `(r, same: Gives(a, b, r))`. Hoisting then
     binds the equation for every number at once.
   - The instance is a key, so a call is direct and one instruction, as
     tokens.md already says of functions of a trait.
   - What stays in values.md: the table of which number has which
     instance, NaN, the two roundings, addresses, and erasure at the
     numbers.
2. **Move the description of the library out of values.md** (9 rows). This
   covers the laws, the operations and their formers, the conversions, and
   the tables of `Natural` and `Integer` functions. Each is the declaration
   in its file, with library.md linking it. Session #837 works on this
   split.
3. **A builtin by attribute, checked by its equations, in place of
   "What the checker treats specially"** (1 row and its corollary). The
   kernel already checks the equations of each computed function. Only the
   list of names goes.
4. **A literal owes that it fits, a hole** (3 rows into 1, and the keyed
   float with it). LUS2015 is the failure of that hole. The keyed and
   refuted cases follow.
5. **Drop LUS5006**: it contradicts syntax.md's order of binding in front,
   which already makes such a program well defined.
6. **Infer a measure for a top-level definition alone**: the restriction
   costs a mechanical rewrite and buys nothing.
7. **One policy for keyed constants** (per copy, or every value of a
   finite key), and LUS6004 read for self-calling local functions as a
   cycle of one.
8. **Smaller fixes of the text**:
   - negation of a float;
   - two literals in a comparison where nothing runs are `Natural`;
   - `pair.0.1`;
   - the `name#fuel` of cycles;
   - the duplicates: injective, `.Uninitialized`, jumps, budgets, rule 5,
     compiled per value, LUS2022 and LUS5002 in a lambda;
   - the how-not-what passages go to their modules and to compilation.md.
