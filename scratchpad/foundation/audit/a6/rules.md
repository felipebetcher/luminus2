# The rules of `language/proofs.md`, judged

Each row is a rule of the chapter that is not `keep`. "Sure" says how sure
I am, and what would settle it where I am not. Probes are in `p/`; the
ones new to this pass are `p/lex_disjunction.lus`, `p/rules_probe.lus` and
`p/record_goal.lus`.

## Rows

### Proofs (the opening) and the `decided` term

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| A hole of a function type to a goal is decided under its parameters, `function (h) { _ }` | duplicate | keep it here; syntax.md:508 ("A hole whose type is a function into a goal form … is decided under its parameters") points here | one rule, two texts | high |
| A function type to `Empty`, `Not(P)` or a name that computes to one "is decided as it stands" | special case | drop the sentence: a function type to a goal is decided under its parameters, bare `_` or lambda alike | `Not(P)` is `function (p: P) -> Empty`, a function type to a goal, so the rule above already covers it. The compiler takes a bare `_` for any goal (p/intro.lus `under_bare`) | high |
| **The hypotheses**: those the evidence reads, in this order | how, not what | move to `luminus_elaborator/src/decided.rs` | two decided terms of one goal are one value (In the core), so no program sees which hypotheses a term holds | high |
| **The evidence**: a certificate, a reading, a term | how, not what | compiler docs | no program sees what kind of evidence the term has | high |
| **The locals**: the closed term, its binder order, locals read as values | how, not what | compiler docs (`read_locals`) | how the term is written; no program can tell | high |
| **Who checks it**: checked once; past the budget, keep the first certificate | how, not what | compiler docs | errors.md already says no answer depends on a budget | high |
| Transport is `cast`, `match` on an erased `Equal`, compiling to the value | duplicate | theory.md, **Cast** keeps it; one link here | stated in full at theory.md:540 and rule 5 | high |

### Decided arithmetic

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| A `Lexicographic` goal "decided as its two cases": `.LexicographicFirst` or `.LexicographicSecond` of decided holes | no gain (and duplicate of syntax.md:1245) | decide the disjunction: refute the hypotheses with both cases negated, in one problem with a split. The term is a `match` on the decision of the first order. Better as the general rule: a goal that is a proposition `type` whose constructors each hold goals (an `Or` of goals) is decided as their disjunction | Trying each case alone is incomplete. With `a <= c` and `b < d`, the goal holds: either `a < c`, or `a == c` and `b < d`. Yet neither case follows alone, so it is refused (p/lex_disjunction.lus: LUS3001 "neither of its two cases does"). That is a loop whose first measure stays put or falls while the second falls, a common shape. Lean's `omega` refutes the negated disjunction as a whole for exactly this reason. Sound: the term splits on a decidable order | high |
| A proposition is read by its head as written; `NaturalLess(a, b)` read as `<=` of the successor; computed one call at a time | how, not what | keep the one observable sentence, "the error shows the goal as written"; move the rest to compiler docs | `0 < 1` and `4 < 4` get the same verdict whether the head or its body is read; only the message differs | medium: settled by checking that no goal changes verdict when computed first |
| A goal that computes to `Unit` holds by `.()` | special case | general rule: a hole whose type is a `type` of one constructor is that constructor, its index equations decided and each field a hole. This covers `Unit`, records of goals and `Full` | the compiler already accepts a hole at a record of goals, a rule stated nowhere (p/record_goal.lus); `valid.rs` decides "a tuple of goals" inside `Valid` | medium |
| A goal not proved holds where a hypothesis computes to `Empty` | special case | one rule for all holes: any contradiction in scope decides a hole of every kind. That means a hypothesis computing to `Empty`, hypotheses the arithmetic refutes, constructors that meet, a cycle, a difference whose sides meet | as written it covers arithmetic goals only. An `Empty` or `a < a` in scope does not decide an `Equal` goal (p/empty_eq.lus: LUS3002). SMT-based provers (Dafny, F*) prove any goal from an unsat context | high |
| **Terms**: the list of interpreted definitions (`natural_sum`, `truncated_difference`, `half`, … `modulo`) | by name; duplicate of theory.md, **Arithmetic** | one table of interpreted operations, shared by conversion and the hole. Each definition is marked in the library by an attribute naming its operation, and the compiler reads the attribute. The procedure stays in the compiler | two lists of the same operations already differ: theory.md reads `+`, `signed_difference`, `integer_negation`, `* k`, `natural_difference`; proofs.md reads more. Rocq's `lia` gets its operators from declarations the library registers (`zify`'s `Add Zify BinOp`), not from a list in the tactic | medium: the set is closed by the theory, so what is gained is one place, not more programs |
| `natural_operation` and `integer_operation` at a closed operation are the function it names | special case | drop: "any other call is read through its definition where conversion reduces it" already gives it | at `.Sum` the `match` of `natural_operation` reduces to `a + b` (p/terms2.lus `op_sum`). The sentence exists only because naming them puts them in the "read by its rule" list | high |
| `size(T)` and `align(T)` at a closed `T`; `size(Array(T, n))` is a product | special case | drop: `size` is `size_of(layout(T))`, read through its definition | `layout(Array(T, n))` computes to `Layout.Array(layout(T), n)` (tests/memory/layouts.lus `open`), and `size_of` of that is the product. Note the text's "atoms otherwise" is contradicted by its next sentence; `size(Array(u8, n)) == n` passes (p/terms2.lus `size_local`) | medium |
| Over `Part` and `Rational`: "each rests on the laws the library states (`part_bottom_is_positive`, …)" | by name | the library marks the laws the procedure rests on, as for the interpreted operations | low gain | low |
| `bitwise` is never computed while a number is open, unfolded only where conversion compares it with another head; same for `to_bytes` (`Valid`) | by name | an attribute of the library: a definition unfolded only on closed arguments or when conversion compares heads. That is Rocq's `Arguments f : simpl nomatch` / `Opaque`, Lean's `@[irreducible]`. Then the closure's "`bitwise` equal when its arguments are" is plain congruence and goes too | two definitions handled by name with one rule; any new definition that is expensive to unfold needs the same | high |
| "except an `Equal(.C(fields), .C(fields))` where the body already has the scrutinee as the constructor" | how, not what | compiler docs | an equation of a value with itself states nothing; reading it changes no verdict | high |
| The equations of the steps "in the order the steps found them, the goal first" | how, not what | compiler docs | order of reading; the problem is a set | high |
| "Every hypothesis in scope is read; … a goal not proved where a limit bit is LUS9002" | duplicate | errors.md, **Limits** keeps it | errors.md:78-99 says the same of every budget | high |
| **Hypotheses the checker makes**, group 1: fixed-integer `Not(Equal)`, `Not(Not(Equal))`, `Equal` with a literal, by named lemmas; and **Built in**: the range facts of each `natural(x)` and `integer(x)` | special case; by name | one declared structure: the library declares a view of a type into `Natural` or `Integer` (`natural` on unsigned, `integer` on signed) with its injectivity and its range. The procedure reads equations and differences of the type through the view, and states the range of each atom it meets. This is Rocq's `zify`: an `InjTyp` instance holds the injection and its range predicate together | the same knowledge sits in two rules and five lemma names. A new numeric type (a `Wrapping`, a bounded index) gets nothing today. With the view it gets all of it by one declaration | medium-high |
| Group 2: what the closure proves of atoms is given back as atom = atom, atom = closed value, a call by a literal | special case | Nelson–Oppen with purification, which the chapter itself cites: every term the closure shares with the arithmetic is a shared variable, and every equality the closure derives between shared terms is passed, to a fixpoint | as written, `Equal(.Some(a), .Some(b + 1))` gives no `b < a` (p/last.lus `ctor_fact`: LUS3001). Purification names `b + 1`, so `a = b + 1` would pass. Under the rule as written, "what the constructors say of a hypothesis is a fact of the scope" (Decided equality) holds only for atoms | high |
| "read once with what comes before, then read again with these"; "a made hypothesis is a term under the names in scope" | how, not what | compiler docs | a schedule; the fixpoint above replaces it | high |
| `Empty`: "`absurd()` asks it" | duplicate | syntax.md, `match` (l.869) keeps `absurd`; here only "Empty is decided as a contradiction" | same sentence twice | high |
| Outcomes: "the procedure always ends; … the repair for a slow goal is a lemma"; "a goal outside the fragment … is proved by a lemma" | how, not what | drop or move to a guide | advice, not a rule | high |
| Outcomes: "The facts it reads … are a budget of the run; passing it is LUS9003" | unclear | LUS9002, as errors.md says | errors.md:93-99: "a hole or a search that passes a budget of … Decided arithmetic … is LUS9002". proofs.md: "passing it is LUS9003". LUS9003 is "an error inside the compiler" | high |
| **The certificate**: what it is, "its format is the compiler's" | how, not what | keep only "the trusted part is the check of the certificate" (already in language/README.md) | no program sees the certificate | high |
| **The problem**: sorts, scaling by the lcm, `u - v`, how each guarded fact and quotient is encoded | how, not what | keep the meaning only: "linear arithmetic over the integers and the rationals, each interpreted operation by its definition, a `Part` above zero". Move the encoding to `luminus_decide` | one encoding of many; a correct other one accepts the same programs | high |
| "A quotient of one kind is never another's unknown: `natural_total_quotient(a, 2)` is not `half(a)`" | how, not what | drop | the facts pin both unknowns, so the procedure proves them equal anyway: `natural_total_quotient(a, 2) == half(a)` passes (p/rules_probe.lus `halves`) | high |
| **In the core**: two `decided` terms with one goal are one term | special case | drop; theory.md's "two proofs of one proposition convert" gives it | every goal of the arithmetic is a proposition | medium |
| **Contents**: the steps of `content_at` over `update`, `append`, `[e; n]`, `take`, `drop`, `contents`, each a named lemma | by name; special case | conditional rules of computation. A lemma `function (…, condition: G) -> Computes(lhs, rhs)`, `G` a goal form, is read by the two procedures (never by conversion), its condition decided where it is read. The steps then become library lemmas marked as such | theory.md's rules of computation are the general mechanism, minus conditions. Isabelle's `simp` and Lean's `simp` rewrite with conditional lemmas whose side conditions a decision procedure discharges. Then any list function the library proves facts of (`set_nth`, `reverse`, …) steps without a compiler change | high |
| **Contents**: the steps of `length` | duplicate; by name | one place, as conditional (here unconditional) rules of computation in the prelude | memory.md:428-438 lists the same steps and has drifted from proofs.md: no `set_nth`. The compiler follows memory.md (map.md: `set_nth` missing) | high |
| Where neither `Equal(i, j)` nor its negation is decided, check under each | special case | the split on any undecided condition of a conditional rule | the same split serves `append` (`i < length(l)`), `take` and every rule a library adds | high |
| **`Full`**: holds where the closure holds `.Initialized(v)` with `Filled(v)` | special case; duplicate of tokens.md:216-230 | the general hole of a one-constructor type (row above, `Unit`): `Full(c)` has one constructor at index `.Initialized(value)`. The hole is it, `value` found by deciding `c == .Initialized(value)`, `filled` a hole. tokens.md links here | tokens.md restates the three ways `Full` holds ("from a fact in scope, from `Filled` of the value the steps reach, or as a cell of an array in hand") | medium |
| `Full` at `content_at(cells, i)` by `content_of_filled_cells_is_full` | by name | the library declares the lemma as an answer for `Full` (an instance), as `Allocator` declares `splits` | one lemma named by the compiler; the next needs a compiler change | medium |
| **`Filled`**: the seven lemmas `prepend_keeps_cells_filled` … `update_with_filled_keeps_cells_filled` | by name | the lemmas declared as the instances that answer `FilledCells` over each list former | the structure (look at `T`, then at the value) stays; only the lemma table moves | medium |

### Decided equality

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| "The proof is `congruence` over the tuple of the arguments that differ"; "a chain of `transitivity`, `symmetry` and `congruence`" | how, not what | compiler docs | proof irrelevance: no program sees the proof | high |
| A field `e.f` is the function that takes it; `Equal(e, (a, b))` gives `Equal(e.f, a)` | special case | drop: a tuple or record is a constructor, taken apart by injectivity, and eta (theory.md) reads `e` as `(e.f, …)` | the constructor rules already say it | medium |
| A goal between `contents(x)` and a list of `.Initialized` cells is the goal between `x` and their values | by name; duplicate of syntax.md:500 ("Unification goes under `contents` of the prelude, which is injective") | a declared injectivity law: the library states `contents` injective, and unification and the closure take apart any function so declared. The same law serves the numeric views above | two chapters name one library function; the compiler implements neither (map.md) | medium-high |
| "These hold of what the closure makes equal, read again until nothing is new; each equation … spends the work of the definition (LUS9002)" | duplicate | errors.md, **Limits** keeps the budget; "to a fixpoint" stays as part of the closure's definition | errors.md:85-87 states the work of equations taken apart | high |
| "A `Not(Equal(c, d))` whose sides the closure makes equal is a contradiction for every goal of Decided equality; for a goal of Decided arithmetic the program brings it in, `none: Empty = _;`" | no gain | the one-contradiction rule above: it decides the arithmetic goal too | `meets` in p/rules_probe.lus (`h: Not(Equal(t, t))`, goal `count(m) <= 3`) is refused (LUS3001) and accepted once `none: Empty = _;` is written. The program is sound (`Empty` in scope), and the line buys nothing: the closure already runs for every arithmetic hole (group 2) | high |
| "The chain proves the goal at the type it is stated at: an equation between two erased arrays at `List(Content(T))` proves nothing at `Array(T, n)`" | unclear | settle whether such an equation can be written | memory.md says an array is the list of its cells and a list stands where an array is expected; yet `Equal(T = List(Content(u64)), a, b)` with `a, b: ghost Array(u64, n)` is a type mismatch (p/equality4.lus `arrays`: LUS2001). If it cannot be written, the sentence speaks of nothing | low: settled by the rule of memory.md on what type an array has as a list |
| **Cases**: "An equality is not split"; only a `type` with no index is split | no gain | split an equality goal as a refutation is split, and split indexed types by the unification of `match` | `cycle` (p/rules_probe.lus): `Equal(next(next(next(c))), c)` holds in each case and is refused (LUS3002). The `match` with three `.Reflexivity` branches, which the hole could write, is accepted (`cycle_by_hand`). Rocq's `destruct c; reflexivity` and Lean's `cases c <;> rfl` do exactly this. The number of splits is already a limit | high for equalities; medium for indexed types |
| "A contradiction decides goals only. A branch whose hypotheses contradict still gives a value: `absurd()`, `match h { }`, a body left empty" | duplicate | syntax.md, `match` (l.869-875) keeps it | same text | high |
| **The same address**: `at_cell(at, i)` and `at_cell(at, j)` where arithmetic decides `i == j`; the `from` of an `at_offset`; two ranges of equal counts, cast | special case | drop: congruence with numeric arguments decided by the arithmetic (the rule two bullets up) gives all three, and the cast is Equal types | each is a call compared at a number | medium-high |
| "An address inside a range of a range is brought into the array by the three laws of addresses of `memory.lus`" | special case | the three laws as rules of computation in `memory.lus` (theory.md), so conversion brings the address into the array | a named handful of laws read by the compiler is what rules of computation are for | medium |
| **Apart**: fields of one record before a cell, cells or ranges of one array, two cells of static memory, static against the frame or a constant, a local with an address against static memory | by name | each is a law of `memory.lus`, proved in `model/` where the model has it, read as a fact; the rule keeps "apart where the closure holds `Not(Equal(p, q))`" | `model/` already proves `apart` and `apart_ranges` as moves (model/theories/access.v:478, 490). Static memory is not modelled at all (model/README.md:593), so these structural rules are trusted but sit in no trust list | medium |
| "A candidate proved the same answers … LUS4008, with the counterexample" | duplicate | tokens.md, The search for tokens (l.108-121) keeps it | same rule | high |

### No size

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| "The tag is what rule 2 asks: a `type` that is used once and needs a tag is in the program" | duplicate | syntax.md, **The class of a `type`** (l.573-575) keeps it | same rule | high |
| **No size**: the list of types with no byte | unclear; duplicate | one list, in compilation.md's **Layout**; here only "`NoSize(T)`: the layout of `T` has no byte" | The same words carry two meanings. compilation.md:35: "`Text` has no size of its own, and neither has any other declared type of class `free` or `linear`" (no size = unknown size). proofs.md: "a declared type of class `free` or `linear` has the size the backend gives it", and `Text` is a type "whose layout is not known", which "has a size". The size-0 cases are also a second copy of the layout rules | high |
| **`NoSize`** hole: "`.Reflexivity` where the size computes to 0, or a fact … matched first-order; otherwise LUS3003" | unclear | make `NoSize` a judgment read off the type like `Splits`, with facts at every part, and its own code. Or else drop LUS3003 and say it is a goal of the arithmetic | The prelude defines `NoSize(T)` as `size_of(layout(T)) == 0`, a goal form of the arithmetic, and the compiler decides it so: a failure is LUS3001 and LUS3003 is raised nowhere. The opening of the chapter instead lists `NoSize` among judgments whose facts "hold at a part of the asked type". As arithmetic, a fact `NoSize(T)` cannot answer for `(a: T, b: Tok)` (the size of a record rounds by alignments, which is not linear; p/nosize.lus `f1`). As a judgment it can | high that one reading must go; medium that the judgment is the right one |

### Equal types

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| "At an argument of type `Type` it does so only where both are again one former that unification takes apart, a `type`, `Pointer` or `Array`"; "`F` is a `type`, a declared former, or a stuck call of a type former" | no gain | cast `F(…, a, …)` to `F(…, b, …)` along `a == b` for any `F`, a variable or a stuck call included, at any depth of `Type` arguments | the cast needs congruence (`a == b` gives `F(a) == F(b)`), which holds for every function. Injectivity is not used. `G(n)` to `G(m)` with `G` a parameter is refused (p/rules_probe.lus `stuck_top`, `stuck_inner`: LUS2001). Lean's `▸` and Agda's `subst` transport along any motive | high |
| "`Pointer`, `Array` and `FixedInteger` are injective: unification takes them apart as it does a `type`" | duplicate; special case | theory.md:515 keeps "two applications of a declared former are compared by their arguments, and unification takes them apart". Drop the list of three | theory.md states it of every declared former; the three names add nothing | medium-high |
| The function of a `congruence` the checker writes is passed what it would name, by `congruence_with` | how, not what | compiler docs | how a term is written; no program sees it | high |
| `Pointer(S)` of a some-type against `Pointer(F(p))` is viewed at `F(p)` | duplicate | memory.md, views of a some-type (l.221-231) keeps it | same rule | medium |

### `Valid`

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| The lemmas of the hole: `numbers_read_as_integer`, `numbers_at_read_as_integer`, `pieces_of_retyped_address_are_same`, `array_of_plain_is_plain` | how, not what | compiler docs | which lemma proves a field is not seen | high |
| A tag only from closed numbers or a `u8` of the scope by a `match` on `t == i`; a niche "from closed numbers only" | special case | a tag or niche byte is read where the arithmetic shows it equal to the number of one constructor, or bounds it among them (then split) | the rule for a tag byte from the scope is that already, done one way; a niche from bytes the arithmetic fixes is refused for no reason. Rarely written | low |

### Depth, `Splits`, `Objective`

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| The walk shared by `depth`, `Splits`, `Objective` (and `Capturable`, `NoMask`): fields of every constructor, `Self` at the same parameters counted once, a `match` by its branches, function types, a variable by a fact at a part | duplicate | one rule in Proofs, "a judgment read off a type", stated once. Each judgment gives only its leaves | written three times with small differences ("`Self` as in `Splits`", "a `match` … ([Depth](#depth))"). This is how Rust treats its auto traits `Send` and `Sync`: one structural rule over fields, with leaves declared per type | high |
| `depth` leaves: `Mask` reaches its bound, `Trade` its sides and bound, `Invariant` and propositions nothing | by name | each declared former states its reach by a law of the library. The chapter already does this for allocators: "the law `shallow` of an allocator bounds `A.Owned(…)`" | one mechanism for `A.Owned` already exists; the named list is the second | medium |
| `Splits` leaves: `Allocation`, `Stake`, `Seen`, `Shell` split; `Effects`, `Prophecy`, `Own`, `Trade`, `Cell`, `SequentialCell`, `Turn` do not | by name | library declarations, as Rust's `unsafe impl Send for T` and `impl !Send for Rc<T>`. The allocator's `splits` fact is already this | the default "any other declared tracked type does not" stays; only the positive cases need a declaration | medium-high |
| `Objective` leaves: `At`, `Invariant`, …, `Prophecy` are; `Access`, `Frozen`, `In`, …, `Releases` are not; "one of class `linear` is where this list says so, as `Thread(R)`" | by name | library declarations as for `Splits` | same argument | medium-high |
| **`Capturable`**: "A fact `Capturable` or `Objective` in scope answers for a part not decided" | duplicate | keep it here; syntax.md:763-768 (Functions) points here | stated in both | high |

### The classical module

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| `choice` erased: a runtime `match` is LUS4003, stuck under `constant` (LUS2029); two calls at one `T` are one value | duplicate | keep as an example. Each follows from a general rule: erased results (theory.md), LUS4003 (syntax.md, `match`), LUS2029 (values.md, an `external` with no equation), proof irrelevance | not separate rules; probes confirm each (p/classical2.lus) | high |

## Missing

- **A hole of a record or a one-constructor type of goals.** The compiler
  accepts `(low: a <= b, high: b <= a) = _` and `Facts(a, b) = _`
  (p/record_goal.lus), and no chapter says so. The general rule ("a hole
  of a `type` of one constructor is that constructor, its index equations
  decided, its fields holes") would also cover `Unit`, `Full` and part of
  `Valid`.
- **Disjunctive goals.** Only `Lexicographic` is a disjunction the hole
  decides. An `Or` of goals (`x <= 3 or 5 <= x`) is not decided at all.
- **`NoMask` has no declaration.** concurrency.md:48 calls it "`NoMask(S)`
  of the prelude"; neither `tests/std/prelude.lus` nor
  `library/prelude.lus` declares it, though library/invariant.lus:181 uses
  it.
- **The trust list.** language/README.md lists the trusted parts. It names
  neither `array_length` ("the trusted base gains `array_length` alone")
  nor the structural apartness of addresses (static memory, frame,
  constants), which `model/` does not prove.
- **Which hypotheses a judgment hole reads** (`Splits`, `Objective`,
  `depth`) when its type holds an unknown: **When** speaks of arithmetic
  goals only.

## Count

121 rules: **keep 59**, how, not what 15, duplicate 14, special case 14,
by name 11, no gain 4, unclear 4. A row of two kinds counts under the
first it names.

## Proposals, those that remove or merge the most first

1. **One rule for judgments read off a type**, Rust's auto-trait pattern.
   One walk, shared by `depth`, `Splits`, `Objective`, `Capturable`,
   `NoMask`, `NoSize` and `Filled`: fields, `Self`, branches of a `match`,
   function types, facts at every part. The leaves are declared by the
   library as facts, not listed by name. This merges three copies of the
   walk, removes five lists of library names, and settles `NoSize`.
2. **Conditional rules of computation.** theory.md's `Computes` rules
   gain a condition, decided by the hole, and a split where the condition
   is open. This replaces the steps of the contents, both copies of the
   length steps (one already drifted), the range-of-range laws and the
   `Full`-of-filled-cells lemma. It also gives any later list lemma steps
   with no compiler change.
3. **Equalities shared between the two procedures, and numeric views.**
   Nelson–Oppen with purification, plus a declared view of a type into
   `Natural` or `Integer` with its injectivity and range (Rocq's `zify`).
   This replaces group 1, group 2, Built in, `contents` injectivity and
   the field/tuple rule, and accepts constructor facts over sums
   (p/last.lus).
4. **One contradiction rule and proof by cases for every goal.** Any
   contradiction in scope decides a hole of any kind. Equality goals and
   indexed types are split as refutations are. This accepts `meets`,
   `cycle` and `direct` (now refused) and removes `none: Empty = _;`.
5. **Move the "how" out of the chapter.** 15 rows (the hypotheses a term
   holds, its locals, the certificate, the encoding of the problem,
   reading orders, lemma names) go to the compiler's module docs.
6. **One table of interpreted operations**, shared with theory.md's
   conversion and marked in the library, plus an "unfold on demand"
   attribute for `bitwise` and `to_bytes`. This drops `natural_operation`
   and `size`/`align`, which follow from reading through definitions.
7. **`Lexicographic`, and `Or` of goals, decided as a disjunction.** This
   accepts p/lex_disjunction.lus, now refused.
8. **Casts along congruence for any function.** This accepts `G(n)` to
   `G(m)` with `G` a variable, now refused, and drops the
   `Pointer`/`Array`/`FixedInteger` list.
9. **Apartness of addresses from laws of `memory.lus`** proved in
   `model/`, and the same address by congruence. This removes the
   structural list and puts what is trusted on the trust list.
10. **Fix the contradictions**: LUS9003 against LUS9002 for the facts
    budget, and "no size" meaning both "size 0" and "size unknown".
