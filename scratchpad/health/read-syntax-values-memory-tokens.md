# The rules of syntax, values, memory and tokens read against their code

The rows of `rules.md` in state `rules` whose last column is `searched`,
for `syntax.md`, `values.md`, `memory.md` and `tokens.md`: 54 rows. Each
rule's text was split into cases, each case was looked for in the code
the row names and in what that code calls, and the cases with no code or
with code for some shapes only were probed. Lines of `language/` and of
`compiler/crates/` are those of `6744bae4f`. A place is
`crate/src/file.rs:line`, the prefix `luminus_` left out. Probes are
under `probes/`, each checked alone with `compiler/target/debug/luminus
check --root std=library FILE`, built at `6744bae4f`.

## Summary

### Counts

| Verdict | Rules |
|---|---|
| whole | 31 |
| partial | 10 (two of them, `syntax.md#blocks/bindings` and `memory.md#layout`, partial because part of the code was not read) |
| not read | 13 |
| **total** | **54** |

`rules.md` gives about 62 for this set. The 54 are the rows whose last
column starts with `searched`. Four more rows of these files were read
only at their comments (`syntax.md#match/usage`, `syntax.md#termination`,
`values.md#constants-and-keys/what-the-checker-evaluates`,
`memory.md#a-record-in-a-cell`); they are not in this reading.

### Cases with no code, by theme

**Positivity.**
- A local function that calls itself is not read by the parameters it
  uses positively (`syntax.md` 725): `rules/src/positive.rs` reads only a
  `Declaration::Definition`. Probe
  `syntax-inductive-types-through-a-definition-that-calls-itself.lus`:
  `Rose` with a local `tuples` in its field is LUS5004, where the same
  as a top-level definition is accepted.
- A call of a definition inside its own body is read by its parameters
  only where it is one application with nothing over it
  (`positive.rs:394-396`). Same probe: `self(n = k, T = T).left` makes
  `Pairs(n = count, T = Self).left` LUS5004.
- Under a `match` that does not reduce: "nor in the hypotheses of its
  branches" and "it is no `match` on an address" (`syntax.md` 703-704)
  have no code in `positive.rs`. Not probed: the first may be implied by
  the reads of the scrutinee and the constructor; the second needs an
  access inside a field type.

**Hypotheses of a branch.**
- "A run where no declaration plays them states no hypothesis"
  (`syntax.md` 1001-1002) holds for the default branch only. A branch
  with an equation left calls `equal_of_role`
  (`checker_asking/src/library.rs:90-107`), which is LUS1004. Probe
  `no-roles/main.lus` (checked with no root `std`).

**Refinement.**
- "A call that is no term stands in no type; a hole reads it as the
  call, with the hypothesis of the branch" (`syntax.md` 973-975): not
  found in the places read. Not probed.

**Captures.**
- The family of an `ap` is entered as an erased position
  (`typing/src/equality.rs:306`), not as a type position, against
  `syntax.md` 845; a mention there is a capture. The proof of a `cast`
  is walked as a type position (`equality.rs:294`), which 843-845 does
  not list. No probe shows a difference: `ap` is written only by the
  checker.
- "A hole decided inside mentions only what its goal and its hypotheses
  mention" (`syntax.md` 846-847): not found.

**Keys.**
- "A proof a keyed term owes ... is a hole decided at the definition,
  with the key a variable, by cases where its type is finite"
  (`values.md` 828-830): not found. Not probed.

**Errors said twice.**
- A variable of the program given to a binder of a function the checker
  runs is LUS2029 and LUS2030 on the same term
  (`values-constants-and-keys-functions-the-checker-runs.lus`); a key
  given one is LUS2030 alone. `count/src/replay/closed.rs:80-88` says a
  part that met a fault is not computed.

**A fault of the compiler on a form the text names.**
- A top-level definition with no written type whose value is a
  constructor applied to a lambda is LUS9003 (Malformed):
  `first = Wrap.Make(f = function (a) { a });`
  (`tokens-traits-and-instances-fault.lus`). `tokens.md` 539-540 names
  `Order(u64).(...)` as the way to write an instance where nothing gives
  the type. With the type written, inside a body, or with a named
  function, it is accepted.

**Stated by the code itself.**
- `checker/src/labels.rs`: "Not read yet: a token given back in the
  entry of a label, which does not reach the label's body"
  (`values.md#loop/the-translation`). Not probed.

### Where the code decides by shape, position or a name

- **A path that is refined** (`syntax.md` 960): `checker/src/expression.rs:2331-2386`
  (`refined_path`) recognises a scrutinee written as a name followed by
  field steps alone, from a local with no value and no cell, where a
  statement stands in front. Any other path goes to the abstraction of
  the expected type (`checker_tokens/src/motives.rs`). The probes found
  no program answered otherwise (`syntax-match-refinement.lus`), but
  the case is decided by syntax in the checker, beside the unification's
  rule for a variable: three places for one refinement.
- **A call inside its own opening** (`positive.rs:394-396`): by the
  shape of the spine, one application (above).
- **The proof of a quotient's `match`** (`checker/src/rows.rs:2294`): a
  function local of exactly three binders. The text says "one that
  gives it at `a`, `b` and `related`", so this follows it.
- **The parameters of `Quotient`** read by position, `T` then `Related`
  (`typing/src/matching.rs:2015-2016`): the role fixes them.
- **The address of a declared value** (`typing/src/declarations.rs:123-129`):
  by the role's table `Table::Address`, which is also `Thread`'s
  (`checker/src/definition.rs:1228`); harmless, since a `Thread(R)` is
  `linear` and refused first.
- **The cycle of a definition** is found by the checker
  (`checker_state/src/termination.rs`) and stated to the rules, which
  check it where the block ends (`stated_termination`, not read). This
  is the architecture's division, not a shape; it is noted because
  `rules.md` names `terms` and conversion as the places.

### The text, where it is silent or contradicts itself

- `syntax.md` 680: whether a former **of the cycle** is "another former"
  whose positive parameters may hold `Self`. The code refuses
  (`positive.rs:322-329`); probe `syntax-inductive-types-positivity-cases.lus`
  (`Forest`, `Wrap`).
- `syntax.md` 1418 says a record that holds what may not end "may be a
  key"; 1423-1426 say that in a `constant` it stands only as an argument
  of a former or the base of a projection. The code follows the second:
  `syntax-termination-in-a-record.lus` (`as_key`) is LUS5003.
- `values.md` 67: `natural(1)` as written has no width and is LUS2002;
  the sentence's example is no program (`values-literals-integers.lus`).
- `memory.md` 270-272: a field mentions what occurs in its type "after
  evaluation with definitions folded"; `typing/src/cells.rs:12` says
  "as written". Not probed.
- `memory.md` 17-20 and 27-28: two cells of no size "are at any
  address", and two addresses of two allocations "are apart whatever
  their types". `conversion/src/addresses.rs:223-234` answers apart
  whatever the size; its one reader is the relation of tokens, where
  that is sound.

### Places in `rules.md` that are wrong or short

- `values.md#literals/natural`: the peeling of closed offsets is in
  `values/src/numbers.rs:873-931` (`Operation::LessOrEqual`,
  `drop_common`), not `conversion/src/arithmetic.rs`.
- `values.md#constants-and-keys/constants-that-change`: the maker of
  LUS2034, "not located", is `count/src/constant.rs:283-296`
  (`StuckAt::Path`), `count/src/replay/closed.rs:229,315`, and
  `typing/src/binders.rs:813-817` for a constant a loop writes.
- `syntax.md#termination/when-a-definition-unfolds`: where a cycle is
  whole is `checker_state/src/termination.rs`; where a call does not
  unfold on a projection or an application of a variable is
  `values/src/evaluate.rs:3348-3393` (`measured`).
- `syntax.md#termination/fuel`: the `Accessible` role is read only by
  the checker's inferred fuel (`checker/src/measure.rs`); a written fuel
  has no code of its own.
- `syntax.md#match/refinement`: also `checker/src/expression.rs`
  (`refined_path`) and `checker_tokens/src/motives.rs`.
- `syntax.md#match/a-match-on-a-quotient`: the proof is found by
  `checker/src/rows.rs:2268-2350` (`respected`).
- `tokens.md#a-look`: also `count/src/replay/uses.rs:461-533`
  (`looked`), where the three conditions are.
- A stale comment: `typing/src/cells.rs:885-887` says a field that
  mentions another is "not cut yet"; the body cuts it (:910-925).

### What was not read

The code of these was not read through, and their sections say so case
by case: the loop and its translation (`checker/src/loops.rs`,
`labels.rs`, `measure.rs`, `typing/src/join.rs`); what runs
(`count/src/replay/compiled.rs`); the checker's memory
(`values/src/evaluate.rs`, `conversion/src/equation.rs`); the binding in
front (`checker/src/front.rs`, `checker_tokens/src/in_front.rs`); the
count of paths (`count/src/replay/uses.rs` but `looked`); views
(`typing/src/cell_views.rs`, `checker_tokens/src/viewed.rs`); the mend
(`typing/src/cells.rs:1329-1535`); the length of a content
(`checker_search/src/contents.rs`); `rep` (`conversion/src/rep.rs`);
bytes and `Valid` (`checker_search/src/valid.rs`,
`checker_tokens/src/reinterpreted.rs`); `typing/src/keys.rs`;
`rules/src/copies.rs` past its comment; decided arithmetic's reading of
parts and rationals (`conversion/src/reading.rs`); the search's cut
below part 1 (`checker_tokens/src/pieces.rs`). Where a rule rests on
these, its cases were probed where a program could show them.

## syntax.md

### `syntax.md#definitions/declared-values`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 268: a declared value in the program is an address, a value of the role `Pointer`: accepted | `typing/src/declarations.rs:123-129` (`known_head` is a former of `Table::Address`); the role maps to the table at `checker/src/definition.rs:1228` (`Role::Pointer \| Role::Thread`) | `syntax-definitions-declared-values.lus`: `external port: Pointer(u64)` and the same behind a name `At = Pointer(u64)` accepted |
| 271: a declared value of class `free` of any other type is LUS2031 | `typing/src/declarations.rs:115-122,130` (`in_program == Yes && used_once == No && !address`) | same probe: `u64`, a record `Pair`, `Option(Pointer(u64))` are LUS2031; `Bool` and `Natural` accepted, which is right: both are `ghost` in the library |
| 273: a declared value of class `ghost` is an erased constant, assumed | `typing/src/declarations.rs:115-116` (a mark `ghost` or `tracked` is not in the program), else `class_of` answers `in_program` not `Yes` | same probe: `external page: ghost u64` accepted |
| 274-276: a declared function to `Empty`, erased or tracked, states that its binders never hold together | no code of its own: a declaration is assumed (`declared_class` returns `Declared::Function` at :105-107); the rule states a meaning, not a verdict | not probed |
| 276-277: one that runs never returns | `count/src/replay.rs:912-926`: a binder whose type is `Built::Never` ends the path | same probe: `die(code = 1);` closes a function to `u64` with nothing after it, accepted; `tests/usage/an_end_never_reached.lus` has it under a `match` |
| 277-281: a mark before the type says how the name holds the value, and the rules read the class so held | `typing/src/declarations.rs:60-62` (`Obligation::Fits`), :108-110 (`held` at the mark), :115-116 | same probe, `ghost u64` |

The address is recognised by the role's table, as the text says ("a
value of the role `Pointer`"). The table `Address` is also that of
`Thread`; a `Thread(R)` is `linear`, so `nothing_gives` refuses it first.

**Verdict: whole.**

### `syntax.md#inductive-types/positivity`

The paragraph *Under a `match` that does not reduce* (700-709) has no
lead-in ending in a period, so it is no rule of its own; its cases are
here.

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 667-669: `Self` in a field only as the type of the field or the result of a function type, never in a binder of one (LUS5004) | `rules/src/positive.rs:256-303` `strictly`: a sort stands (:260), a function type refuses an occurrence in a binder (:268-278) and reads its result on (:279-280), a tuple type reads each field on (:282-290) | `tests/inductive/positivity.lus` (field, result, tuple) |
| 669: the check is made after formers are unfolded | `positive.rs:258` (`force`), :418-424 (a call of a definition opened), :436-441 (a local with a value opened) | `tests/inductive/positivity.lus` (`Bush`) |
| 670-671: over every type of a cycle, types that mention one another through the definitions they call being one cycle | `positive.rs:134-157` reads every former of the block; the block is the strongly connected part of mentions (`names/src/blocks.rs`, not read); a definition of the block in work counts as an occurrence where none may stand (:244-245) | not probed |
| 673: no type of the cycle in an index of the result of a constructor (LUS5004) | `positive.rs:193-208` (`occurs` on each index of the result) | `probes/syntax-inductive-types-positivity.lus` (`Bad`) |
| 673: no type of the cycle in an index of a type of the cycle in a field | `positive.rs:321-338`: for a former of the block, `positive` is empty, so every argument, parameter or index, is read by `occurs` | see the next row |
| 680-681: `Self` inside an argument of another `type` follows whether its body uses the parameter only positively; `List(Self)` accepted | `positive.rs:325-338`, `positive_parameters` :570-644 | `tests/inductive/positivity.lus` (`Rose`, `Holding`) |
| 680 (silent): an argument of another former **of the cycle** | `positive.rs:322-329` reads it as no argument may hold the type (`of_block`), parameter or index | `syntax-inductive-types-positivity-cases.lus`: `Forest = type { Make(trees: Wrap(Forest)) }` with `Wrap` of the cycle using `T` positively is LUS5004. The text refuses only an index of a former of the cycle; whether a parameter of one is "another former" it does not say |
| 682-684: a `type` uses a parameter positively where it stands in its fields as `Self` may and in no index of a constructor's result | `positive.rs:611-615` (`constructors_stand` with `Sought::Parameter`), the index check :203-207 | `tests/inductive/positivity.lus` |
| 684-689: `Equal` uses no argument but `T` positively; `Self` given there refused | the same, `Reflexivity` gives `left` as an index | `syntax-inductive-types-positivity-cases.lus`: `Make(same: Equal(T = proposition Type, left = Self, right = Empty))` LUS5004 |
| 689-691: a declared former: `contained` as a field, `unused` anything | `positive.rs:347-352` | `tests/inductive/positivity.lus` |
| 692: `positive` refused | `positive.rs:353-355` | `probes/syntax-inductive-types-positivity.lus` (`Through`) |
| 692-693: `negative` or mixed refused | `positive.rs:353-355` | `syntax-inductive-types-positivity-cases.lus`: `Sink(Self)` with `T = negative` LUS5004 |
| 696-697: a binder the declaration does not name is mixed | `polarities.of(position)` gives `Mixed` (`terms`, not read) and :353 | `syntax-inductive-types-positivity-cases.lus`: `Two(T = u64, U = Self)` with only `T` named, LUS5004 |
| 697-698: in an argument the walk enters, the parameters of a constructor are not read, its fields are | `positive.rs:181-191` (fields from `fields_of`, numbered after the parameters) | not probed |
| 700-702: under a `match` that waits, `Self` may stand in its branches where no type of the cycle occurs in the scrutinee, the types or bodies of what it reads, and no constructor of one | `positive.rs:506` (`occurs` with `choosing`: through every type, a constructor of the block counts, :241-243; a definition of the block counts, :245) | `tests/inductive/self_under_a_stuck_match.lus` (`Bad`) |
| 703: nor in the type of the `match` | `positive.rs:503-523` (the motive) | not probed |
| 703: nor in the hypotheses of its branches | **no code**: `strictly_branches` reads the scrutinee and the motive, not the hypotheses a branch states. They are made of the scrutinee and the constructor's fields and indices, so an occurrence there is one in the scrutinee or the constructor's type, which the two reads above see; the clause may add nothing. | not probed |
| 703-704: it is no `match` on an address | **no code** in `positive.rs`. A `match` on an address is a `match` on `Primitive::Tag` (`typing/src/tags.rs`), whose value is `v`; the field type would need an access in scope to write one | not probed |
| 704: each branch strictly positive | `positive.rs:549-563` | `tests/inductive/self_under_a_declared_call.lus` |
| 705-707: an application or projection whose head is such a `match` is read as the `match` with it in each branch | `positive.rs:478-482`, :554-558 | `tests/inductive/self_under_a_declared_call.lus` (a function type's result) |
| 707-709: any other stuck term that holds an occurrence is refused: a variable applied, or a field of one | `positive.rs:442`, :457-474 (no `match` on the chain: `occurs`), :427, :432-434 | `syntax-inductive-types-positivity-cases.lus`: `F(Self(F))` with `F` a parameter, LUS5004 |

Beyond the text: a `match` met again inside its own branches
(`positive.rs:524-529`, `again`) is read as a stuck term, and a
scrutinee whose type is not a former applied at its weak head
(:496-502) too. Neither case is in the text; both refuse.

**Verdict: partial.** No code for "nor in the hypotheses of its
branches" and "it is no `match` on an address"; the first may be implied
by the reads of the scrutinee and the constructor. The text is silent on
a parameter of a former of the cycle, which the code refuses.

### `syntax.md#inductive-types/through-a-definition-that-calls-itself`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 720-721: a call of a definition is opened and its body read by these rules | `rules/src/positive.rs:418-424` (`unfolded`, the definition pushed on `opened`) | `tests/inductive/positivity.lus` (`Bush`) |
| 721-722: a call of it inside its own body is read by the parameters it uses positively | `positive.rs:386-417`: inside its opening (:388-392), `positive_parameters` (:403), each argument read on or by `occurs` (:404-415). **Only a call with one application and nothing over it**: `[(_, None), (_, Some(Apply))]` at :394-396; any other spine falls to `occurs` | `syntax-inductive-types-through-a-definition-that-calls-itself.lus`: `self(n = k, T = T).left` inside `Pairs`, then `Pairs(n = count, T = Self).left` in a field, is LUS5004 |
| 722-724: those parameters are the greatest set that stands, found by taking away each that fails | `positive.rs:596-633` (all assumed, each that fails taken away until nothing changes); the answer kept only where it leaned on nothing outer (:639-642) | not probed |
| 725: a local function is read with the values it was made with as variables | **no code**: `positive_parameters` and `body_at_variables` read only a `Declaration::Definition` (:586-594, :648-653). A local with a value is opened (:435-441), but its call of itself inside that opening has a head that is no `Definition`, so it falls to `strictly_on_chain` and `occurs` | `syntax-inductive-types-through-a-definition-that-calls-itself.lus`: `Rose` whose field type is a block binding a local `tuples` that calls itself, `tuples(n = count, T = Self)`, is LUS5004 at the field; the same as a top-level definition is accepted (`tests/inductive/positivity.lus`, `Bush`) |
| 725-726: an argument for such a parameter is checked by these rules; any other holds nothing being defined | `positive.rs:404-415` | same probe: `Arrow(n = count, T = Self)`, with `T` left of an arrow in the body, LUS5004 |
| 727-728: where the body names a type being defined, it is read once more with each parameter a variable | `positive.rs:398-401`, `body_stands` :672-691 | not probed |
| 728-730: `Rose(count: Natural, children: Tuple(count, Self))` accepted | the above | `tests/inductive/positivity.lus` (`Bush`) |

**Verdict: partial.** No code for a local function. A call of the
definition inside its own body is read by its parameters only where it
is one application with nothing over it; a projection of it refuses.

### `syntax.md#functions/what-no-lambda-captures`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 828-831: no variable whose type `Objective` refutes or does not decide (`In`, `Acquires`, `Releases`, a type with one in a field) is captured, LUS4028 | `count/src/replay/captured.rs:66-86`: the captured type judged by `Judgment::Capturable` (`conversion/src/judgment.rs`), a fault `CaptureOfFactNotObjective` where it does not hold | `tests/judgments/capture.lus` |
| 831: a mention in the body | `count/src/log.rs:2266-2285` (`captured`, called by the rule of a variable, `typing/src/forms.rs:2116`): a local made before the innermost lambda, outside a type position | `tests/judgments/capture.lus` |
| 831: a mention in what the checker solved there | the same rule of a variable, run by the driver of a finished term over a solution (architecture, Unknowns) | `syntax-functions-what-no-lambda-captures.lus`: `need(v)` with `seen: In(v) = _` left out inside a lambda, LUS4028 |
| 832: in a lambda of any kind | `captured` reads the innermost lambda whatever its kind (`log.rs:2267`) | `tests/judgments/capture.lus` (one that runs, one erased) |
| 832: in a local function of any kind | the same: a local function is a lambda to the count | `syntax-functions-what-no-lambda-captures.lus`: `g = function (n: u64) -> u64 { keep(v, seen); n }` LUS4028 |
| 835-836: a capture is a path; `pair.n` captures that field alone | `log.rs:2290-2294` (`capture_narrowed`), called at `typing/src/forms.rs:1154` | `tests/judgments/capture_by_path.lus`, `capture_by_a_longer_path.lus` |
| 837-838: the type judged by `Objective`, what is captured held at `ghost`, so a token counts as objective | `Judgment::Capturable` walks the parts as `Objective` does, a `tracked` former capturable by its class (`judgment.rs:26-44`, the module comment; the arm at :866 read) | not probed |
| 839-841: a part the judgment does not decide (a type variable, an application of one, a stuck call) is asked of `Capturable` | `captured.rs:52` (`JudgedFacts::Among(capture.environment)`): the facts among the locals of the environment | `tests/judgments/capture.lus` (`generic`, `open`) |
| 842: what the lambda binds inside counts as its binders | `log.rs:2270` (`made_since(lambda.locals)`) | `tests/judgments/capture.lus` |
| 842-845: a mention in a type position is no capture: a binder's type, a lambda's or local function's type, a result type, a `match`'s motive and branch hypotheses, the types of a `cast`, the family of an `ap` | `log.rs:2253-2259` (`enter_type`), called from 26 places of `typing` (`binders.rs:633,650,758`, `matching.rs:1231,1306,1702,2037,2269`, `forms.rs:1280,1308,1927,2006`, `equality.rs:294` (`cast`), `join.rs`, `cells.rs`, `cell_views.rs`, `tags.rs`). **The family of an `ap`** is entered by `enter_erased` (`equality.rs:306`), not `enter_type`, so a mention there is a capture. `ap` is written only by the checker, along a `match` on `Equal` whose family is the motive; a lambda as family is a lambda of its own, erased with a sort for result, which captures anything by the next rule, so the difference may never show. **The proof of a `cast`** is inside `enter_type` (`equality.rs:294` to the `leave` at :94), which the text does not list | `syntax-functions-what-no-lambda-captures.lus`: a `match` on a proof made from `seen` inside a lambda is LUS4028, so a scrutinee is not walked as a type |
| 845-847: a hole decided inside mentions only what its goal and its hypotheses mention | not found: no code in `captured.rs` or `log.rs` reads a decided hole; a decided proof is a term the checker writes, walked by the rule of a variable where it names a local | not probed |

**Verdict: partial.** The family of an `ap` is walked as erased and not
as a type position, against the list of 843-845; no probe could show the
difference. The proof of a `cast` is walked as a type position, which
the list does not name. "A hole decided inside mentions only what its
goal and hypotheses mention" was not found in code.

### `syntax.md#functions/capture-by-the-result`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 851-856: an erased lambda whose result is objective, decided under its binders, captures anything | `count/src/replay/captured.rs:55-67`: kind `Erased` and `Objective` of the result (`capture.result`, set by `lambda_result`, `log.rs:2318-2327`) with the environment's facts, then `continue` | `tests/judgments/capture.lus` (`refutes`) |
| 856: so a refutation `Not(P)` captures freely | the same: `Empty` is objective | `tests/judgments/capture.lus` (`refutes`) |
| 851 (by contrast): an erased lambda whose result is not objective captures by the rules above | `captured.rs:55-67` falls through to `Capturable` | `syntax-functions-capture-by-the-result.lus`: an erased lambda giving `In(v)` that captures `seen` is LUS4028 |
| 857-858: a lambda that runs captures by the rules above even where it gives a proposition | `captured.rs:55`: only `Kind::Erased` takes the exemption | `syntax-functions-capture-by-the-result.lus` (`gives_proposition`), LUS4028 |

The result is judged with the facts of the environment the capture
stands in (`JudgedFacts::Among`, :52), not with no fact: a fact
`Objective(T)` in scope makes a result `T` objective. The text says
"decided under its binders"; whether a fact of the scope counts is not
said.

**Verdict: whole.**

### `syntax.md#match/unification`

The rule runs from 881 to the next lead-in at 946, so it holds the
paragraphs on the type of the scrutinee and on coverage too.

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 881-882: the indices give a list of equations, left to right | `conversion/src/constructors.rs:136-180` (`index_equations`, each at the type of its index under those before, on its own side) | — |
| 882-884: each step takes the first equation a rule fits, each side at its weak head and up to conversion | `conversion/src/unify.rs:132-157` (`unify_from`: a step that defines a variable starts the list again, :145-148; one that waits moves on), :164-165 | — |
| 884-885: a proof that decided arithmetic decided is read by its goal | not found in `unify.rs`; `Head::Decided` is read by `mentions.rs:427-431` as its term. Not read further | not probed |
| 888: two sides that convert: dropped (K) | `unify.rs:178-179` | — |
| 889-894: a variable against a term not mentioning it, of one type, a field or a local with no definition: solved, applied to the rest | `unify.rs:183-206` (`value().is_none()`, `refine_local` in place) | — |
| 892: of two variables, the one bound later is solved | `unify.rs:189-191` (compares `Local`s, made in binding order) | — |
| 892-894: a term mentions the variable where the type of a variable of it bound after it does | `unify.rs:200` (`through_types_after(local)`) | — |
| 895-898: an equation at a type of one value is dropped | by conversion, which has eta for one value (`unify.rs:11-13`, :178): the rule is folded into the first | — |
| 899: a variable under constructors only: no unifier | `unify.rs:207`; under a constructor only where values are one by constructors (`mentions.rs:316-337`) | — |
| 900-901: one constructor twice, or two tuples: an equation per field, appended in order | `unify.rs:248-286`, `pairs` :325-361; appended after the others :149-152 | — |
| 901-902: a closed `Natural` counts as `.Zero` or `.Successor` | `unify.rs:217-222` (`unify_numbers`, `constructor_form`) | `syntax-match-a-known-value.lus` (`closed`) |
| 903: two different constructors of one type: no unifier | `unify.rs:248-250` | — |
| 903-904: two constructors of two types fit no rule | `unify.rs:173-177` (the types apart: waits) | — |
| 906-910: the last three read a type whose values are one by constructors; no rule takes `.Class` apart | `unify.rs:245-247` (`by_constructors`), `mentions.rs:325-329` | — |
| 912-915: every rule asks first that the sides have one type | `unify.rs:171-177` | — |
| 915-918: the scrutinee against the constructor is the last equation, read once the indices are decided | `constructors.rs:102-124` (only where `left` is empty) | — |
| 920: no unifier omits the constructor whatever was left before | `unify.rs:153` | — |
| 920-923: equations left are hypotheses, in order; one of two types is dropped | `typing/src/matching.rs:938-950` (`bound_equations`), :1670 | — |
| 923-924: with an equation left, the fields are bound and the scrutinee not refined | `matching.rs:673-682`, `at: if typed { constructed.value } else { scrutinee }` | — |
| 924-925: the same procedure answers rule 5 and No size | one `fit` (`constructors.rs:81`) called by `typing/src/matching.rs:610,2210`, `typing/src/search.rs:66`, `count/src/matching.rs:41`, `constructors.rs:66` | — |
| 927-929: the type is a `type`, a tuple type or an address of one; any other is LUS2013 | `matching.rs:979-1003` (`taken_apart`: no former is `NotAnInductive`). A record or a tuple is refused there (`RecordMatched`, :999-1001); the checker takes a `match` on one apart before (not read) | `syntax-match-unification.lus`: a `match` on a record and on a tuple accepted; on a function LUS2013 |
| 931-932: an omitted constructor needs no branch; every other does (LUS2014) | `matching.rs:1594-1609` (`Entry::Omitted`, `Entry::Missing`) | `syntax-match-unification.lus` (`missing`), LUS2014 |
| 932-939: a branch for an omitted constructor is accepted, no code, its fields bound as declared, its hypotheses the equations it began with, checked at the motive at its constructor, never returns | `matching.rs:617-647` (`unreached_branch_begins`, `dead: true`) | `tests/` has it (`matching/`) |
| 943-944: a row that earlier rows cover is accepted, and is no code | `matching.rs:1631-1656`: a default with no constructor left is `unreached_branch_begins` | `syntax-match-unification.lus` (`covered`) accepted |

**Verdict: whole**, but for the reading of a decided proof by its goal
(884-885), which was not found in `unify.rs` and was not followed
further.

### `syntax.md#match/refinement`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 959: in each branch the scrutinee is its constructor in the whole context | a variable: the unification defines it in place (`conversion/src/unify.rs:202-205`, `values/src/value.rs` Refinements), so every type that names it reads the constructor | — |
| 960: a name or a path is refined as it stands | a path: `checker/src/expression.rs:2331-2386` (`refined_path`): **only** a scrutinee written as a name and field steps alone, from a local with no value and no cell, where a statement stands in front: each record is opened in front and the `match` is on the last field's local. Any other path is the next case | `syntax-match-refinement.lus`: `p.flag` and `o.inner.flag` refine `h: Holds(p.flag)`; `q.flag` after `q = p` and `p.flag` as an argument are accepted too |
| 960-963: a name of the top level keeps its value; its occurrences in the expected type, as written, read as the constructor; an unreached branch checked at that type too | `checker_tokens/src/motives.rs:25-29` (`abstracts`: any scrutinee that is no local), :37-57 (`motive_read_off`, `quote_abstracting`) | not probed |
| 964-967: an occurrence is a name, a path or a value that waits; a constructor written out is a value form, not an occurrence: `match Flag.A` at `F(.A)` checks `.B` at `F(.A)` | `quote_abstracting` (`rules`, not read) | `syntax-match-refinement.lus` (`written_out`) accepted |
| 967-970: any other expression is first a binding with no name; its occurrences in the expected type read as it where the abstracted type checks; else a mismatch names what stayed unrefined | `motives.rs:47-56` and `family_motive` :62-78 (where the family does not type, the constant motive) | `syntax-match-refinement.lus` (`by_call`: `match pick(n)` at `Answer(pick(n))`) accepted |
| 970-971: in the branch the binding is the constructor, not its value | the abstracted motive at the constructor (`matching.rs:1936-1945`, `branch_type`) | not probed |
| 971-973: a name bound to a value is that value: after `B = pair(n).bottom;`, `match B` refines `pair(n).bottom` too | `abstracts` reads the scrutinee's weak head (`motives.rs:26`), so a local with a value is its value | `syntax-match-refinement.lus` (`through_binding`) accepted |
| 973-975: a call that is no term stands in no type; a hole reads it as the call, with the hypothesis of the branch | not found in the places read | not probed |
| (one value) a scrutinee of a type of one value is not abstracted | `motives.rs:27-28`: not in the text of this rule | — |

Three places decide the refinement: the unification for a variable,
`refined_path` in the checker for a path recognised by its syntax, and
the abstraction of the motive for anything else. The path a program
writes with another step (an index, a dereference) or from a local with
a value goes to the abstraction, which reads only the expected type; the
probes did not find a program where that answers otherwise.

**Verdict: partial.** No code found for 973-975 (a call that is no term
read by a hole as the call). The path case is decided by syntax in the
checker.

### `syntax.md#match/a-known-value`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 977-979: where the scrutinee is a binding whose value computes to the constructor of the branch, each field is that field of the value | the last equation (`conversion/src/constructors.rs:106-113`): the scrutinee at its weak head is the constructor, so injectivity (`unify.rs:248-268`) gives an equation per field, and each field, a variable, is solved as the value's field (:202-205) | `syntax-match-a-known-value.lus`: `p == x` by `.Reflexivity` after `s = Natural.Successor(x)`; also through a call, `s = make(x)` |
| 977-979: or to a tuple | `unify.rs:270-286` | `syntax-match-a-known-value.lus` (`tuple`, by a binding by a pattern) |
| 980-981: a closed `Natural` above zero is `.Successor` of its predecessor | `unify.rs:217-222` | `syntax-match-a-known-value.lus` (`closed`: `p == 4`) |
| 981-982: any other scrutinee binds its fields as new values | the equation waits and is a hypothesis (`matching.rs:1670`) | — |

**Verdict: whole.**

### `syntax.md#match/the-hypotheses-of-a-branch`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 984-986: after its fields, an erased hypothesis with no name for each equation left, in order, `Equal(left, right)` at the type of the sides | `typing/src/matching.rs:1663-1695` (`hypotheses`), :1697-1708 (asked in a type position), :1789-1808 and `states_equation` :954-975 (what the driver states is the known `Equal` of the equation) | `tests/` (`matching/`) |
| 986-988: the scrutinee against its constructor is the last equation: where `e` is no name the branch could refine, `Equal(e, .C(fields))` | `conversion/src/constructors.rs:106-113` | — |
| 988-990: where the unification solved it, no hypothesis | the equation is dropped by the unification | — |
| 991-992: a branch for an omitted constructor has the equations it began with, indices then scrutinee | `matching.rs:623-630` | — |
| 992-995: the default branch has one for each constructor with a branch of its own: `function (fields, Equal(e, .C(fields))) -> Empty` | `matching.rs:1631-1656`, `exclusions` :1343-1370, `states_exclusion` :696-790; the driver's type: `checker_tokens/src/motives.rs:117-175` (`excluded`) | — |
| 996-1000: of a `type` with an index, the equation is of the tuples of indices and value | `motives.rs:182-232` (`indexed_sides`), `matching.rs:850-930` | — |
| 1000-1002: `Equal` and `Empty` are those of their roles; **a run where no declaration plays them states no hypothesis** | for the default branch: `motives.rs:103-110` (no role in scope, none stated) and `matching.rs:1816-1820`. **For an equation left, no**: `motives.rs:100` calls `equal_of_role` (`checker_asking/src/library.rs:90-107`), which is an error LUS1004 where no `Equal` is played | `no-roles/main.lus`, checked with no root `std`: a `match` on `Vector(add(a, b))` whose branch `.Empty` leaves an equation is **LUS1004** "the checker states an `Equal` here ... this run does not play them all"; the text says the branch states none |
| 1003-1006: read by a binder left out, decided arithmetic and equality, and casts | the readers, not read here | — |
| 1006-1007: a field matched by `_` or left out gets a name the program cannot write | `matching.rs:545-553` (binders opened with no name), :581-586 | — |
| 1007-1009: a hypothesis is about the value before the branch: a write in the branch does not change it | no code of its own: a hypothesis is a value in the region, which a write does not change. Not followed | not probed |
| 1009-1010: a binding by a pattern with `else` leaves the hypotheses of its pattern to the rest of the block | `matching.rs:2196-2374` (`Taking`, the hypotheses of the statement's pattern, :2338-2374) | not probed |

**Verdict: partial.** A run that plays no `Equal`: a branch with an
equation left is LUS1004 where the text says it states no hypothesis.
The default branch follows the text.

### `syntax.md#match/a-match-on-a-quotient`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1116-1117: a value of `Quotient(T, Related)` has one branch, `.Class(value = x)` | the one constructor of the `type` (`typing/src/matching.rs:2005`); a quotient is told by `values_of(..).by_constructors()` being none (`typing/src/proposition.rs:231`), and its parameters read by position, `T` then `Related` (`matching.rs:2015-2016`), as the role fixes them | `tests/equality/quotients.lus` |
| 1117-1118: it owes `function (a, b, related) -> Equal(R, branch(a), branch(b))` | `matching.rs:1948-1953` (`owes`), `Respecting::begin` :2004-2051 (three names, `Related(a, b)` applied), `next_side` :2055-2096 (the branch at each, written or asked), `AskingRespects::answer` :2155-2169 (`states_equation`) | `tests/equality/quotients.lus` |
| 1118-1120: where `R` depends on the class, the left side is the branch at `a` cast to `R(.Class(b))` | `matching.rs:2080-2086` (`cast_value(from, to, left)`; between types that convert the cast is its value, :2001-2003) | not probed |
| 1121: where `R` is a proposition it owes nothing | `proposition.rs:201-217` (`match_reads`: a motive that is a proposition owes nothing) | `tests/equality/quotients.lus` |
| 1121-1123: the proof is a local of that type in scope, or one that gives it at `a`, `b` and `related`, or else a hole | `checker/src/rows.rs:2268-2329` (`respected`): each local of the scope, innermost first, whose type is the goal, or a function of exactly three binders (:2294) that fit the three names and gives the goal; else `hole_quietly` :2330-2350 | `tests/equality/quotients.lus` (a function, a hole), `quotients_errors.lus` (none, LUS2002) |
| 1123: it is erased, and no computation reads it | `matching.rs:2037` (`enter_type`), :1996-1999 | — |
| 1123-1125: a binding by a pattern on a class, where the block gives data, is LUS2060 | `matching.rs:1500-1506` (`stated_holds`, `match_reads` on the type the statement states, `QuotientRead`); and `forms.rs:2592-2599` for a finished term with no proof | `tests/equality/quotients_errors.lus:44` |

The proof is looked for in the checker (`rows.rs`), not in the rules;
the rules check what is given (`states_equation`). A function that gives
the proof with a binder left out besides the three is not found
(`telescope.count() != 3`); the text says "one that gives it at `a`,
`b` and `related`", so this follows it.

**Verdict: whole.**

### `syntax.md#blocks/bindings`

The paragraph *A call that is no term* (1205-1221) ends its lead-in
without a period, so it is no rule of its own; its cases are here.

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1183-1184: `name: T = e;` declares a type; a mark at the head of `T` is the binder's | `typing/src/forms.rs:487-543` (`DeclaringBinding::answer`: the type a sort, the mark kept), :587-589 (`Obligation::Fits` of the mark) | `tests/` (`usage/`) |
| 1184-1188: the value runs once; what flows into the binder is counted at the class of the binder | `forms.rs:523-525` (`enter_held(type_, mark, Given::name())`: the value stands as given to a binder of that type and mark) | not probed |
| 1188-1191: without `ghost` the value is code: a call runs, a `match` on a value in the program takes it apart | the same position; no erased position is entered | `tests/actions/calls.lus` |
| 1191-1194: written `ghost`, an erased position: a call that is no term is not there, nor what may not end | `enter_held` with the mark `ghost`; LUS4021 from the verdict | `syntax-blocks-bindings.lus` (`ghost_call`: `held: ghost Resource = make(word)` is LUS4021) |
| 1196-1197: `e;` discards: a `linear` value is a usage error, a `free` or `ghost` one dropped | `checker/src/statements.rs:570` (a statement with no name, `bind(check, None, None, value)`); the count gives LUS4001 | `syntax-blocks-bindings.lus` (`discards`: `make(word);` LUS4001) |
| 1197-1200: a call as a statement, or bound by a pattern that leaves them out, puts each `tracked` and erased field of its result in scope with no name; so does `e;` whose value is erased | `statements.rs:570` binds the value with no name; the fields with no name are opened by the search for tokens (`checker_tokens/src/in_front.rs`, not read through) | `syntax-blocks-bindings.lus` (`statement_fields`: `give(word); spend(token = _)` accepted) |
| 1200-1203: a goal form of decided arithmetic is then a hypothesis, a fact found by its type, a token with no name found as a named one | the readers (`proofs.md`, `tokens.md`); not read here | not probed |
| 1205-1207: a call that is no term inside an expression is bound in front of its statement, left to right, under a name the program cannot write | `checker/src/front.rs` (256 lines) and `checker_tokens/src/in_front.rs` (865 lines), named in `rules.md`; **not read through** | `tests/actions/calls.lus` (arguments, left to right) |
| 1207-1209: its requests are answered where it stands and asked last right after it | the search for tokens; not read | not probed |
| 1209-1210: an action may be an argument, the head of a path or a scrutinee | as above | `tests/actions/calls.lus` (each) |
| 1210-1212: `give().made` takes that field; its other `tracked` and erased fields come into scope with no name | as above | `syntax-blocks-bindings.lus` (`path_fields`: `made = give(word).made; spend(token = _)` accepted) |
| 1214-1219: a block, `match` or `loop` inside an expression that changes an outside local, uses an outside token, gives a new value or holds a call of a loop is bound in front, in the order the statement runs; parts before it read what was there before | as above | `syntax-blocks-bindings.lus`: `y: Natural = x + { mutable x = a; x }` gives `old + a` (accepted) and not `x + a` with the new `x` (LUS2001) |

**Verdict: partial, by reading.** Every case a probe reached answers as
the text says, but the binding in front (`front.rs`, `in_front.rs`) was
not read through, so the cases 1205-1219 rest on probes and tests and not
on read lines. Beside the rule: a statement `Declaration` or `External`
inside a block is LUS9004 (`statements.rs:669-674`).

### `syntax.md#blocks/patterns-in-a-binding`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1223-1225: `pattern = e; rest` is `match e { pattern { rest } }`, accepted when exactly one constructor can unify (LUS2014 otherwise) | `checker/src/statements.rs:571-663` → `rows::bind_rows`; the rule: `typing/src/matching.rs:1280` (`take_statement`), :2196-2262 (`bind`: the constructor of the pattern fits, else `NeverFits`), the others by `next_branch` :1588-1621 (one that fits and has no branch is `MissingBranch`) | `syntax-blocks-patterns-in-a-binding.lus`: `.More(m, rest) = v` with `v: Vector(.Successor(n))` accepted; `.On = f` LUS2014; `.More(..) = v` with `v: Vector(.Zero)` LUS2014 |
| 1225-1228: `pattern = e else { branch* }; rest`: the branches after `else` cover the other constructors, each a value of the enclosing block | `statements.rs:576-581` (the branches), :639-642 (`block_type`: the other branches give the value of the block) | same probe: `.On = f else { .Off { 2 } }` accepted; an `else` missing `.C` LUS2014 |
| 1228-1229: everything of `match` holds of both | the one rule of `matching.rs` (`Split<OfTake>`) | — |

**Verdict: whole.**

### `syntax.md#where-paths-meet/the-end-of-a-path`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1288-1290: a path ends at the `}` of its block, at the end of a branch, where a branch after `else` gives the value of the block around it, and at a call or `break` of a loop | `checker/src/paths.rs:50-70` (`Leaves`, `Way`: a jump, an end of a part in work, the value of a block or of the block around an `else`) | `tests/tokens/what_a_path_closes.lus` (each) |
| 1290-1291: every end, first, makes its value | `paths.rs:232-245` (`closed`: `made` first, named as a statement where anything is closed between) | same test |
| 1291-1295: then the scope closes, last bound first: each access a `Frozen` thawed there frozen again, the cell of each local with an address bound there ended | `paths.rs:309-360` (`close`: the scope since `depth`, reversed; `refreezing::frozen_again`, `cells::end`) | same test |
| 1295: then the value is given | `paths.rs:244` (`Closed`, made only here, taken by every giver) | — |
| 1295-1298: a path that leaves a statement before it ends closes what the statement holds; what a statement thawed is frozen again on every path out | `paths.rs:249-260` (`Closing::Statement`, `Exit`), :343-346 | same test (`twice_over`) |
| 1298-1300: a value used once with nowhere to go is LUS4001: an `Allocation` left there is a leak | the count (`count/src/replay/uses.rs`, not read here) | `tests/` (`usage/`) |

**Verdict: whole.**

### `syntax.md#termination/when-a-definition-unfolds`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1352-1355: the cycle of a definition is whole at the statement that writes the last body among its own and those of every definition of its block it mentions, in body or declared type, through others too | **the checker**: `checker_state/src/termination.rs:6-19` (the strongly connected parts of "the type or the body of `a` mentions `b`", closed where every definition reached has its body), :285 (`writer.close_cycle`); the rules hold it as stated (`rules/src/declaring.rs:140-150`, `close_cycle`) and check it where the block ends against the mentions logged (`stated_termination`, `typing/src/termination.rs:36-41`, not read) | — |
| 1355-1356: from the next statement on it unfolds, in its block and outside | `rules/src/declaring.rs:147-150` (`position_moved`); the machine reads `termination(global)` of the block in work or of a frozen block (`values/src/evaluate.rs:3375-3381`) | `syntax-termination-when-a-definition-unfolds.lus` (`closed_numbers`: `ackermann(1, 1) == 3` by `.Reflexivity`) |
| 1356-1359: before, a call of it is compared as written, inside its own body and in a statement of its block before the last body | no termination stated until `close_cycle`, so no unfolding | same probe (`inside`: `self(n = .Zero) == .Zero` inside the body, LUS2001) |
| 1360-1362: a statement between a declaration and its definition that the cycle does not mention back stands after it; the definition unfolds there | `names/src/blocks.rs` (the block is the strongly connected part; not read) | same probe (`uses_double`: `double(n = 2) == 4` written before the body of `double`, accepted) |
| 1362-1365: a call of a function whose list holds a parameter does not unfold where the argument there is a projection or an application of a variable, alone or under more | `values/src/evaluate.rs:3348-3393` (`measured`: the next argument at a parameter of the list) | `syntax-termination-fuel.lus` (`unknown`) |
| 1366-1367: a function with a fuel computes on a fuel that is known; `ackermann(.Zero, n)` computes for a variable `n` | the same | `syntax-termination-when-a-definition-unfolds.lus` (`on_zero`, accepted); `syntax-termination-fuel.lus` (`known`, accepted) |

`rules.md` names `terms`, `Check::close_cycle` and conversion. Where a
cycle is whole is found by the checker (`checker_state/src/termination.rs`)
and stated to the rules, which check the statement.

**Verdict: whole** (the check of what the checker states, in
`stated_termination`, was not read).

### `syntax.md#termination/fuel`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1369-1373: a fuel is a value of the `Accessible` role, one constructor of `ghost` fields only, so code that runs may take it apart and nothing remains at runtime | no code by the role: a `type` whose fields are all erased is taken apart where code runs by rule 5 (`theory.md`), as any other. The role is read only by the checker's inferred fuel (`checker/src/measure.rs:99-116`) | the text's `log2` block (checked by `coverage.rs`) |
| 1373-1374: a function that calls itself with `fuel.below(less)` recurses structurally on its fuel | `typing/src/termination.rs:21-28`: a piece applied to arguments is a piece, whatever its type | `syntax-termination-fuel.lus` (`log2`) |
| 1374-1376: a written fuel is a parameter with a default, which a caller leaves out, and is part of the function's type | the default of a binder (`syntax.md#application`), nothing of its own | `syntax-termination-fuel.lus` (`called`: `log2(n)`) |
| 1376-1377: a fuel the checker infers is not part of the type | `checker/src/measure.rs` (`again_part`), not read | not probed |
| 1377: such a function does not unfold on a fuel that is not known | `values/src/evaluate.rs:3348-3393` | `syntax-termination-fuel.lus`: `log2(n = 4, fuel = fuel) == 2` with `fuel` a binder is LUS2001 (`log2(2) + 1` left); `log2(n = 4) == 2` accepted |

**Verdict: whole.**

### `syntax.md#termination/in-a-record`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1416-1418: a name held in a field of a constructor or a tuple runs nothing; a record that holds what may not end ends itself | `typing/src/holds.rs` (a field of what the definition holds logs the path, not a mention; module comment :14-26) | `tests/loops/may_not_end.lus` |
| 1418: and may be a key | **refused**: a key is a `constant`, where code has to end, and there the next bullet makes the record a mention | `syntax-termination-in-a-record.lus` (`as_key`: `keyed(k = Ops.(forge = wait, size = 1), x)` with `k: constant Ops` is LUS5003). The text contradicts itself here: 1418 says the record may be a key, 1423-1426 that in a `constant` it stands only as an argument of a former or the base of a projection |
| 1418-1421: followed through a definition's value and a function's result, at any depth, over all branches, and what a call they give back holds | `holds.rs` (paths as a grammar, `luminus_terms::Holds`; the check that each place logged is covered by a stated one) | `tests/loops/may_not_end.lus` (nested, through a cycle) |
| 1423-1428: where code has to end, the record stands as an argument of a type former and as the base of a projection of a field that ends; a projection of a field that may not end, or the record elsewhere, is LUS5003 | `holds.rs` (an argument of a former stands, a projection narrows the path, anywhere else a mention) | `tests/loops/may_not_end.lus` (`sized`, `forged`) |
| 1429: where it runs, a call through such a field is a call of what may not end | `holds.rs` (a mention where the part is taken) | `tests/loops/may_not_end.lus` (`called`) |
| 1430-1434: a binding is transparent; `f = wait;` is a mention, and `f` given to a key or to a binder whose type calls through it is LUS5003 | `holds.rs:18-20` (`holds_bound`) | `tests/termination/bound_then_given.lus` |
| 1435-1437: a field of a function type that runs and takes or gives a value used once counts for none of this | `holds.rs:24-26` | `syntax-termination-in-a-record.lus` (`sized`: `with_linear(start).size` in a `ghost function`, accepted) |
| 1437-1438: the type is read as the constructor declares it: a field of a parameter type `G` is never such a field | as above | `syntax-termination-in-a-record.lus`: `generic(start).size` accepted, `generic(start).held(start)` LUS5003 |
| 1439-1442: a projection of it is still a mention of what it holds; a definition that runs and mentions the record may call such a field, so the mention counts every field; an erased or tracked one counts as an erased position | `holds.rs` (not followed to the lines) | not probed |

**Verdict: whole**, with a contradiction in the text (a record that
holds what may not end as a key), which the code answers by the later
bullet.

### `syntax.md#tuple-types`

The rule is the text of the section before its first lead-in
(1539-1543). The paragraphs after the list (a tuple with no type to
take, a loop's type, one entry) fall under `one-field` and are not in
this reading.

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1539: a tuple type is a list of binders in parentheses, one at least | the parser (`()` is LUS0001); the rule of a tuple type `typing/src/binders.rs:649-652` (`tuple_type`, a type position, then `binders`) | `syntax-tuple-types.lus`: `()` alone is LUS0001 (noted in the file; a syntax error stops the file) |
| 1542-1543: a bare entry stands only in a result | `checker/src/signatures.rs:50,87` (a bare name of a parameter is a field of its name and type; not read through) | `syntax-tuple-types.lus`: `-> (n, flag: Bool)` accepted; `-> (u64, flag: Bool)` LUS2036 (names no parameter); `(pair: (u64, u64))` as a binder LUS2036 |

**Verdict: whole.**

### `syntax.md#tuple-types/fields`

| Case (syntax.md) | Code | Probe |
|---|---|---|
| 1545: a later binder mentions an earlier one bare | `typing/src/binders.rs:649-652` (`binders` over a telescope: each field typed under variables for those before) | `syntax-tuple-types.lus` (`Sized = (n: Natural, items: Array(u64, n))`) accepted |
| 1545-1546: and hides a name outside from that point on | the checker's scope (a binder entered); not read | `syntax-tuple-types.lus`: `(n: Natural, proof: n == m)` with a top-level `n: u64` accepted, so `n` is the field |
| 1546: there is no self name | no `self` is bound by a tuple type | `syntax-tuple-types.lus`: `self` in a tuple type is LUS1004 |
| 1546-1547: inside a type everything counts 0 | `binders.rs:650` (`enter_type`) | — |

**Verdict: whole.**

## values.md

### `values.md#literals/integers`

| Case (values.md) | Code | Probe |
|---|---|---|
| 48-59: one integer type for each sign and width, of one declared former `FixedInteger` of `fixed_integers.lus`, of class `free` | the library (`FixedInteger` plays its role; `rules/src/known.rs:588`, `Known::FixedInteger`) | — |
| 61-63: eight definitions; no integer of 128 bits | the library | — |
| 64-67: a word is read as a number through its view, `natural` or `integer`; the view of a literal is that literal: `natural(1)` and `.Successor(.Zero)` are definitionally equal | `conversion/src/equation.rs` (a declared function computed on literals by the equation of its result, read by the shape of its type, module comment :1-25); the view is a role (`View`) | `values-literals-integers.lus`: `natural(one) == .Successor(.Zero)` with `one: u64 = 1`, `natural(wide) == 300`, `integer(minus) == .Negative(1)` with `minus: i32 = -2`, each by `.Reflexivity`, accepted. **`natural(1)` as the text writes it is LUS2002** "nothing gives the sign and the width": the literal has no type there. The text's example is not a program |
| 69-71: the operations are externals of `fixed_integers.lus`, declared once for the eight types with the sign and the width as keys | the library | — |
| 71-72: a call finds its keys from the type of an operand | `checker/src/operators.rs` (not read through) | `values-literals-integers.lus` (`keyed`: `x + 1` with `x: u32`) accepted |
| 72-73: where both operands are literals the call writes them | `equation.rs` computes the call on literals | `values-literals-integers.lus` (`literals`: `value: u8 = 2 + 3` then `value == 5` by `.Reflexivity`) accepted |
| 75-76: no value of one integer type stands where another is expected | conversion: two applications of `FixedInteger` at other arguments are apart | `values-literals-integers.lus` (`other`: a `u8` for a `u64`, LUS2001) |

**Verdict: whole.** The text's own example `natural(1)` does not type.

### `values.md#literals/floats`

| Case (values.md) | Code | Probe |
|---|---|---|
| 78-80: a literal with a point and a digit on each side, or an exponent, is a float literal | the lexer (`Numeric::Float`, not read) | `values-literals-floats.lus` (`0.1`, `1e400`) |
| 80-81: where a float is expected, a literal with no point and no exponent is the float of the same number | `checker/src/literals.rs:280` (a number at a float type goes to `float_at`) | `values-literals-floats.lus` (`three: f64 = 3`, bits of 3.0) accepted |
| 81-82: `f32` or `f64` by the expected type | `literals.rs:316-387` (`float_at`, `double` from the type) | `values-literals-floats.lus` (`small: f32 = 0.1`, bits 1036831949) accepted |
| 82-84: or `Float(precision)` with the precision a key: one literal for each value of the key | `literals.rs:344-366` (`float_literal` of the library, the single and the double bits) | not probed |
| 84-86: the float nearest the decimal, a tie to the even last digit, an infinity past the largest finite float | `literals.rs:329-336`: Rust's `parse::<f64>()`/`parse::<f32>()`, which rounds to nearest, ties to even, and gives an infinity past the range | `values-literals-floats.lus`: `9007199254740993` (2^53 + 1) is 2^53; `1e400` is the infinity |
| 86-87: `0.1` is the `f64` of bits 4591870180066957722; `-0.0` has the sign bit set | the same | `values-literals-floats.lus`: both by `.Reflexivity` on `bits_of` |
| 87-88: it stands as the float of those bits, a value form | `literals.rs:372-387` (`from_bits(precision, bits).x`) | — |
| 88-89: a number right after a `.` is never a fraction | the lexer, not read | not probed |

**Verdict: whole.** The lexer's part was not read.

### `values.md#literals/natural`

| Case (values.md) | Code | Probe |
|---|---|---|
| 120-121: `Natural` has two constructors; `3` is `.Successor(.Successor(.Successor(.Zero)))` | a literal of `Natural` (`values/src/numbers.rs`, numbers in binary read as constructors; `unify.rs:221` `constructor_form`) | `values-literals-natural.lus` (`three`) accepted |
| 121-125: where both sides of an order carry a closed offset, a tower of `.Successor` or a closed first argument of a sum, the steps are taken in one at both orders; `<` is `<=` with one more on its left | `values/src/numbers.rs:873-931` (`Operation::LessOrEqual`: `drop_common` of the closed layers of both sides, then the call again on what is left). **Not `conversion/src/arithmetic.rs`** as `rules.md` says | `values-literals-natural.lus`: `3 + x <= 5 + y` as `x <= 2 + y`, `5 + x <= 3 + y` as `2 + x <= y`, `<` as `<=`, a tower `.Successor(.Successor(x)) <= .Successor(y)` as `1 + x <= y`, all accepted; `3 + x <= y` is not `x <= y` (LUS2001) |
| 125-128: an equation is no order: `Equal` of two naturals computes by its row; decided arithmetic reads one with offsets | conversion's row of `Equal` (`theory.md`), not read here | not probed |
| 128-132: a call of an order stays the call until computed; its functions are definitions of the prelude; conversion and decided arithmetic read the operations it declares | `numbers.rs` (an `Operation` is read off a call of a declared operation) | not probed |

**Verdict: whole.** The place is `values/src/numbers.rs`.

### `values.md#literals/integer`

| Case (values.md) | Code | Probe |
|---|---|---|
| 134-136: `.NonNegative(value)` and `.Negative(predecessor)`, the number `-(predecessor + 1)` | the library's `type`; a literal written by `rules::integer_spelling` (`checker/src/literals.rs:263-268`) | `values-literals-integer.lus`: `-1 == .Negative(0)`, `-3 == .Negative(2)`, `0 == .NonNegative(0)` by `.Reflexivity` |
| 136: so every integer has one spelling | the two constructors are apart | `values-literals-integer.lus` (`apart`: `match` with no branch on `.NonNegative(0) == .Negative(0)`) accepted |
| 137: its orders are of class `ghost` | the library's declarations | not probed |

**Verdict: whole.**

### `values.md#operators/what-it-owes`

| Case (values.md) | Code | Probe |
|---|---|---|
| 180-181: what an operator owes is a hole, decided by decided arithmetic | `checker/src/operators.rs:17-36` (an operator is a call of the library's external, whose `fits` binder is left out); the search `checker_search/src/decided.rs`, the check `work/src/certificate.rs` (neither read here) | `values-operators-what-it-owes.lus` |
| 181-182: operands run left to right, so `f() > g()` runs `f` first | the binding in front, left to right (`syntax.md#blocks/bindings`) | not probed |
| 182-184: `+` does not wrap or trap; it compiles only where the sum is proved to fit, and the error is the counterexample | the hole of `fits`; LUS3001 says the values that hold the hypotheses and not the goal | `values-operators-what-it-owes.lus`: `x + 1` with `x: u64` is LUS3001 "where natural(x) = 18446744073709551615"; under `x < 10` accepted |
| 184-185: otherwise the program calls a checked or wrapping form by name | the library | — |
| 185-187: no operator stands for an operation of bits; they are called by name and find their keys as an operator does | the library declares `and`, `or`, ... with `sign` and `width` keys left out | `values-operators-what-it-owes.lus`: `and(a = x, b = y).result` at `u32` accepted |

**Verdict: whole**, the search and the check of the hole not read.

### `values.md#loop`

The rule is the section before its first lead-in, 304-431: the list of
*Written variables* to *Locals of the body*. Its code is
`checker/src/loops.rs` (2265 lines), `checker/src/labels.rs` and
`typing/src/join.rs`; I read the module comments, `misplaced_name` and
`not_a_jump` (`loops.rs:289-327`), and `break_value` (:331-347). The
rest was read by its probes only.

| Case (values.md) | Code | Probe |
|---|---|---|
| 322-323: a loop is a function called where it is written; a call is a jump | `typing/src/join.rs` (a join point bound by a statement of the sequence); not read through | — |
| 324: its name is required, in scope in its body only | the checker's frames of loops (`loops.rs:276-288`, `InWork`) | `values-loop.lus` (`after_body`: `turn.break(i)` after the loop, LUS1004) |
| 324-326: `name()` the next turn, `name.break(value)` leaves from any depth | `loops.rs:331-347` (`break_value`: one value or none, else LUS2008) | `tests/loops/` |
| 326-327: `self` names the innermost `function`, never a loop | the scope of `self` | not probed |
| 329-337: written variables: locals bound before, written by `mutable` at any depth; a telescope; the type at entry; LUS2001 at the first call or exit that does not fit | `loops.rs` (the join point's binders); not read | not probed (the probe I wrote rebound to the same type) |
| 338-342: a local with an address the body writes keeps its cell; its access is carried; the content follows the value | `loops.rs:16-18` (`with_cells`); not read | not probed |
| 343-354: invariants: binders that do not run, a telescope, found at entry and call as `= _`, by name `search(upper_ok = proof)`; one that runs is LUS2022 | `loops.rs:15` (`entry_invariants`), :1700 (LUS2022) | `values-loop.lus` (`runs`: `loop turn (k: u64 = 0)`, LUS2022) |
| 355-364: calls: `name()` jumps; `name.break()` leaves with a block of no value; each ends its path; a value used once goes to the turn or exit (LUS4001) | `loops.rs` `jumped`, `turned`; not read | `values-loop.lus` (`found`: `turn.break()` where `(same: n == n)` is expected, accepted) |
| 365-370: a path from the body to a call goes through blocks, branches and inner loop bodies; a part that holds a call is bound in front; the code after is a local function | `labels.rs` (a label for the code after a part that jumps out of itself) | `tests/loops/` |
| 370-372: a call anywhere else in code that runs, as an argument, inside a lambda or under `constant`, is LUS5002 | `loops.rs:291-327` (`misplaced_name`, `not_a_jump`) | `values-loop.lus`: `id(n = turn())` and a call inside a lambda, each LUS5002 |
| 372-373: a loop's name is no value, `break` its only field (LUS2011) | `loops.rs:300-307` | `values-loop.lus` (`f = turn`, LUS2011) |
| 374-379: where nothing runs, `name()` comes back: a run of the loop from the current values | `loops.rs:44-56` (`comes_back`); not read | `values-loop.lus` (`counted`, a `ghost function` binding `total = loop turn {...}` that calls `turn()`, accepted) |
| 380-389: exits: a path with no call leaves the innermost loop; the value has the expected type, the same at every exit; with none, an unknown; a loop with no exit has any type; an exit of a value never built has ended | `meetings.rs` (the exits meet as the ends of a `match`); not read | `tests/loops/` |
| 390-393: after the loop each written variable holds its value at the exit taken; what else is known is what the value of the exit says | the result of the join point opened in front (`loops.rs:10-12`) | `values-loop.lus` (`after`: `n <= i` after a loop that exits on `.No` of `i < n` is LUS3001, as the text says: the exit's value says nothing) |
| 394-407: tokens: a value used once from outside that the body uses and does not write is carried; at each call and exit not taking it, it is in scope at its carried type; a token of an invariant leaves in the value or as a token of the scope; every exit takes the same ones; the tokens a loop takes come back with no name | `loops.rs:4-12, 28-42`; not read | not probed |
| 408-410: locals of the body are new at every turn; a cell ends at the `}` of its block before a jump | `checker/src/paths.rs` (the end of a path closes the cells; read under `the-end-of-a-path`) | `tests/tokens/what_a_path_closes.lus` (`in_a_loop`) |

**Verdict: not read**, for most cases. The code of the loop was read
for the misplaced name and the `break` alone; the other cases rest on
the probes above and on `tests/loops/`. No probe found a case answered
against the text.

### `values.md#loop/the-translation`

| Case (values.md) | Code | Probe |
|---|---|---|
| 642-651: the loop is the function of its written variables, opened parts, carried values, invariants and fuel, to the written variables, the value and what leaves | `typing/src/join.rs` (the join point, typed as Maurer et al.'s recursive join point, module comment); `checker/src/loops.rs:4-12` (its binders: written variables, an erased tuple of the opened parts `opened_tuple` after them, what it carries, the invariants), fuel last (`checker/src/measure.rs`). Not read through | — |
| 653-657: applied at the entry to the current values, opened parts, invariants and the accessibility of the measure; after the loop each `xi` bound to its field | `loops.rs` (the result opened in front); not read | — |
| 657-659: `name(a1..ak)` is the function applied to the current values, the opened parts, the arguments and `fuel.below(_)` | `loops.rs` (`jumped`); not read | — |
| 659-662: every exit and `name.break(e)` is that result; a call that comes back is the same call | `loops.rs` (`comes_back`); not read | `values-loop.lus` (`counted`) |
| 664-667: the code after each `match`, block or loop on the path to a call is a local function called at each end: every call is a tail call | `checker/src/labels.rs` (a label bound in front of the statement); `typing/src/join.rs` (a label is a join point whose body is the rest of its sequence). **`labels.rs` says of itself: "Not read yet: a token given back in the entry of a label, which does not reach the label's body"** | not probed |
| 668-670: the body takes the fuel apart first, `.(below) = fuel;`; an inner loop calls an outer one with the outer fuel's `below` | `checker/src/measure.rs`; not read | — |
| 671-672: an `unbounded` loop is the same without fuel | `join.rs` (`Ends::Unbounded`, `values/src/evaluate.rs:3388`) | — |
| 673-674: the opened parts are erased fields of the result, values with no name after | `loops.rs:36-42` (`part_unknowns`, `opened_tuple`); not read | — |

**Verdict: not read.** The translation is the shape of what
`loops.rs`, `labels.rs` and `measure.rs` write; only their module
comments were read. One gap is stated by the code itself (`labels.rs`:
a token given back in the entry of a label does not reach its body).

### `values.md#constants-and-keys`

The section before its first lead-in, 679-684.

| Case (values.md) | Code | Probe |
|---|---|---|
| 679: `constant e` says the checker computes `e` | `count/src/replay/closed.rs:138-163` (at the end of the outermost constant standing with no fault inside, `constant_whole`), :271-332; `count/src/constant.rs:140-306` (`stuck_in_checker`: the walk to a value form) | `values-constants-and-keys-computing.lus` |
| 679-680: `constant T` is the type of a `T` the checker computed | the modality (One modality, below) | — |
| 680-682: a key is given such a value at every call; the definition is compiled once per value | `rules/src/copies.rs` (a copy is a member and the value forms of its instance binders; module comment and the list of what a copy owes read, the body not) | `values-constants-and-keys-keys.lus` |
| 682-683: a function whose result is `constant U` runs in the checker at every call | see *Functions the checker runs* | — |
| 683-684: `ghost` is another thing | — (no verdict) | — |

**Verdict: whole**, `copies.rs` read at its comment only.

### `values.md#constants-and-keys/one-modality`

| Case (values.md) | Code | Probe |
|---|---|---|
| 696-697: `constant e` has the type `constant T` when `e` has `T`; a value form of `T` fits `constant T` | the rule of a binding with `constant` (`typing/src/forms.rs:508-521`, `enter_constant`) | `values-constants-and-keys-one-modality.lus` (`k: constant u64 = 5` in a body) accepted |
| 698: a value of `constant T` stands wherever a `T` is expected | the same type, read as its value | same probe (`k` returned as `u64`) |
| 698-701: a constant is copied wherever read, so a key, a constant or a binder of a function the checker runs whose type is used once is LUS2018 | `count/src/constant.rs:162-174` (`StuckAt::UsedOnce`), `closed.rs:317` (`ConstantUsedOnce`); the count's `Obligation::Copied` (not read) | same probe: `r: constant Resource` LUS2018 |
| 701-702: and so is a value the checker computes at an instance where its type is used once | `constant.rs:166-174` (asked at each value computed, at its type there) | same probe: `generic(T = Resource, x = ...)` LUS2018 |
| 702-704: a `T` where a `constant T` is expected only where the checker computes it: a mention of a variable of the program is LUS2030 | `closed.rs:206-235` (`NotClosed` at a use of a binder not closed, bound before the constant standing) | same probe (`at_variable`) LUS2030 |
| 704-706: `constant` on a value form or a term of class `ghost` changes nothing | no code of its own: such a term is closed and computes to itself | same probe (`same: u64 = constant 5`) accepted |

A top-level `k: constant u64 = 5;` is LUS2018 (Grammar: `constant T`
stands at the head of the type of a binder or a result). The text says
so; it is noted because *The address of a constant* (791-792) calls a
top-level definition a constant.

**Verdict: whole.**

### `values.md#constants-and-keys/value-forms`

| Case (values.md) | Code | Probe |
|---|---|---|
| 710-711: a literal, a float literal, or the float of the bits of an integer literal | `count/src/constant.rs:184-191` (a literal), :269 (`float_literal`) | `values-constants-and-keys-value-forms.lus` |
| 712-713: a vector literal whose items are all closed | `constant.rs:272-282` (`Known::VectorLiteral`) | not probed |
| 714: a string | `constant.rs:222-229` (`Known::StaticAddress`) | same probe (`name = "luminus"`) |
| 715-716: a constructor or tuple applied to value forms, its erased fields dropped | `constant.rs:192-199`, :209-221, `held_parts` :312-342 (a field held `ghost` not pushed) | same probe (`Pair.(.., proof = .Reflexivity)`) |
| 717-718: an array literal of value forms | `constant.rs:184-191` (the items of a list literal) | same probe (`table`) |
| 719-720: a lambda, which captures erased variables only | `constant.rs:183` (`Value::Function` stands); the capture rule is LUS4004 elsewhere | same probe (`twice`) |
| 721-722: the name of a function, a type, a declared value in the program, a static cell | `constant.rs:200-204` (a member with no arguments), :179-183 (types) | same probe (`given = port`) |
| 723: `.pointer` of a constant | `constant.rs:222-229` | same probe (`at_table = table.pointer` given to a key) |
| 724-725: the address of a field, or of an element at a closed index, inside one of those | `constant.rs:230-241` (`AtOffset`, `Retype`), :347-362 (`fields_of_address`) | not probed |
| 727-730: a vector literal with an item not closed is built when the program runs | the same arm: its arguments in the program are walked, a variable stops it | not probed |

Beyond the list, a sort, a function type, a tuple type and a row type
are value forms (`constant.rs:179-183`): a type given to a key.

**Verdict: whole.**

### `values.md#constants-and-keys/what-is-closed`

| Case (values.md) | Code | Probe |
|---|---|---|
| 732-734: a term is closed when it mentions no variable of the program: a parameter or a name bound by a binding or pattern, held `linear` or `free` | `count/src/replay/closed.rs:165-204` (a binder's `closed`: held `ghost`, or by origin, or by its value), :206-235 (a use of one not closed counts open) | — |
| 734-737: no variables of the program: a variable held `ghost`, a top-level name, a key or binder of type `constant T`, a binder the type of its function calls through | `closed.rs:338-355` (`closed_by_origin`: `Made`, `Constant`, `Allocated`, an erased binding or field), :187 (`Held::Ghost`); a top-level name is no local | `values-constants-and-keys-what-is-closed.lus` (`erased`: a `ghost` binder given to a key is closed, then LUS2029 "stuck at `g`", as Computing says) |
| 737-738: a mention in an erased position mentions nothing that runs | uses in an erased position are not logged as uses (`count/src/log.rs`) | — |
| 738-739: a term that mentions a token is not closed | a token is held `tracked`, not `ghost`, so its binder is not closed | same probe (`with_token`) LUS2030 |
| 739-740: a binding is transparent: a name bound to a closed term is closed | `closed.rs:193` (closed where its value is) | same probe (`bound`) accepted |
| 740-741: a name bound to a call that is no term is a new value, not closed | `closed.rs:237-252` (a call that is no term counts open) | same probe: `f = make()` with `make` an external that is a term gives LUS2029 "stuck at `make()`", not LUS2030; the case of an action was not written |
| 741-742: a name a pattern binds out of a closed value is closed: a `match` on a key is decided in each copy | `closed.rs:192` (a field closed where what it is taken out of is) | same probe (`picked`) accepted |
| 742-743: a block is read once, in order | the replay reads the log once | — |

**Verdict: whole.**

### `values.md#constants-and-keys/computing`

The paragraph *In code that runs* (756-759) has a lead-in with no
period; its cases are here.

| Case (values.md) | Code | Probe |
|---|---|---|
| 745-746: `constant e` normalizes `e`; its value is the normal form, which has to be a value form | `count/src/constant.rs:156-306` (each part read at its weak head, which reads a stuck call by the rules of computation and the equation of an external) | — |
| 746-748: an array literal is a value form of the array type when its length is that of the type, by computation or a cast | the type of the literal (not read) | `values-constants-and-keys-computing.lus` (`table: Array(u64, Four())`) accepted |
| 748-751: otherwise LUS2029, naming the head that stopped it: a parameter, an external with no equation, one that may not end, an operation whose result does not fit | `closed.rs:300-329` (`StuckAt` to `Stuck`), the message `checker_report/src/usage.rs:275` | same probe: `big + 1` "stuck at `big + 1`, an operation whose result does not fit"; `spin(1)` "a call that does not unfold: a declared function with no equation, a definition that may not end, or an action" |
| 751-752: that is the one error: the hole of the operation is not beside it | `closed.rs:80-88, 152-158` (a part that met a fault is not computed) | same probe: `big + 1` has LUS2029 alone. **But** see *Functions the checker runs*: there a variable given gives LUS2029 and LUS2030 on the same term |
| 753: evaluation within the limits of the run | the steps (`constant.rs`, The budget) | — |
| 753-754: a call that is no term runs where it is written, whatever its binder | the binding in front | not probed |
| 756-757: in code that runs a value of `constant T` stands as its value form | the backend | — |
| 757-759: a value code that runs uses holds no token and no address of the checker's memory (LUS2035) | `constant.rs:162-174` (tokens, LUS2018), :252-262 (`Allocated`, LUS2035) | `tests/constants/checker_memory.lus` |

**Verdict: whole.**

### `values.md#constants-and-keys/what-runs`

| Case (values.md) | Code | Probe |
|---|---|---|
| 761-763: a binder runs, and has a layout, exactly where its value is in the program | `count/src/replay/compiled.rs` (what is compiled; not read through); `rules/src/copies.rs` (a binder that runs has a layout at each copy) | — |
| 763-766: the result of a function that is code is such a binder: `-> F(g)` with `F` of two layouts has none; with `g` a key each copy has one | as above | `values-constants-and-keys-what-runs.lus`: `no_layout` LUS6002; `keyed` with `g: constant Flag` accepted |
| 766-769: a function is code where its value reaches the program | as above | — |
| 769-773: a function written inside what the checker computes, not the whole of it, is run by the checker; its binders need no layout | as above | same probe: the text's `Tree` example accepted |
| 784-786: a binder the checker adds is a binder as any other | as above | — |

**Verdict: not read.** `compiled.rs` (417 lines) was not read; the cases
rest on the probe and the tests.

### `values.md#constants-and-keys/keys`

| Case (values.md) | Code | Probe |
|---|---|---|
| 811-812: a binder `name: constant T` of a function that runs is a key, written at a call as any binder | `typing/src/keys.rs` (not read) | `tests/constants/keys.lus` |
| 814-818: at a call that is compiled the argument is computed; stuck, LUS2029 | `closed.rs`, `constant.rs` (the argument of a key is a constant standing) | `tests/constants/keys_errors.lus` (`stuck`) |
| 819-821: mentioning a variable of the caller, LUS2030; at the call a key is erased | `closed.rs:222-233` | `tests/constants/keys_errors.lus` (`runtime`) |
| 822-823: at a call that is not compiled the argument is erased, neither computed nor asked to be closed | the count: no constant standing in a tracked function (`log.rs`, `leaves_the_checker`; not read) | `values-constants-and-keys-keys.lus` (`in_tracked`: a `ghost` variable given to a key inside a tracked function, accepted) |
| 824-826: inside the body a key is a closed value, an immediate; a call through it is a term, direct | `closed.rs:341` (`Origin::Constant` closed) | `tests/constants/` |
| 828: a `match` on a key is decided in each copy | `rules/src/copies.rs` (a `match` on a value the copy knows) | `values-constants-and-keys-what-is-closed.lus` (`picked`) |
| 828-830: a proof a keyed term owes is a hole decided at the definition with the key a variable, by cases where its type is finite | not found in the places read | not probed |
| 831-832: a constant stuck only at keys is computed in each copy, LUS2029 at a copy where it stays stuck | `constant.rs:464-473` (`stuck_only_at_constants`), :376-424 | `values-constants-and-keys-keys.lus` (`of_key`) accepted; `tests/constants/key_stuck_at_own_key.lus` |
| 832-833: a type stuck on a key has a layout | `copies.rs` (layout at each copy) | `values-constants-and-keys-what-runs.lus` (`keyed`) |
| 833-834: `T: Type` and a binder of a family of types are keys without the word | `copies.rs:4-6` (instance binders) | `tests/constants/keys_errors.lus` (`typed_lambda`) |
| 834-836: an instance of a trait is a key whose fields are code addresses | `tokens.md` | — |
| 836-837: a default on a key is allowed; `ghost` on a key changes nothing | — | `values-constants-and-keys-keys.lus` (`defaulted`, `ghost_key`) accepted |

**Verdict: partial.** No code found for 828-830 (a proof a keyed term
owes decided by cases where the key's type is finite); `keys.rs` not
read.

### `values.md#constants-and-keys/constants-that-change`

| Case (values.md) | Code | Probe |
|---|---|---|
| 880-881: a local of type `constant T` has no cell in code that runs | the backend | — |
| 881-882: `mutable n = e;` writes it in the checker, `e` closed, on a path the checker decides | a write is a constant bound anew (`count/src/constant.rs:36-45`, module comment) | `values-constants-and-keys-constants-that-change.lus` (`decided`) accepted |
| 882-890: after a `match` whose subject the checker does not compute, a constant written in a branch stops: LUS2034 once at the `match`, read after or not | `constant.rs:283-296` (the lowest `match` on the spine, its subject stopped: `StuckAt::Path`), `closed.rs:229,315` (`UndecidedPath`). `rules.md` says its maker was not located: it is these two, and `typing/src/binders.rs:813-817` | same probe: `not_read` and `read_after` LUS2034 at the `match` |
| 891-892: a constant written in the body of a loop that runs stops at the loop | `typing/src/binders.rs:813-817` (a constant binder of a loop's join point) | not probed |
| 894-896: two branches that write one value stop as any two | `constant.rs:283-296` (no eta for sums) | same probe (`same_value`) LUS2034 |
| 896-898: an or-pattern is a branch for each constructor it names | the rows (not read) | not probed |
| 898-899: a constant bound inside a branch meets no other path; a key is written the same way | — | same probe (`inside`) accepted |

**Verdict: whole.**

### `values.md#constants-and-keys/the-checkers-memory`

| Case (values.md) | Code | Probe |
|---|---|---|
| 901-904: under `constant` and in a function the checker runs, code runs with memory of its own at the target's layouts | `values/src/evaluate.rs`, `conversion/src/equation.rs` (allocators, reads and writes by the equations of their declared types); not read through | `tests/constants/checker_memory.lus` |
| 906-909: the allocators, the read and the write, `move_array`, `index`, `slice` have equations; `checker_heap` | `equation.rs` (module comment) | same test |
| 910-911: an allocation never fails; past the limit of memory the evaluation stops | `Limits::space` | — |
| 912-917: an external with no equation is stuck; `address` or `expose` of an address of the checker's memory too; such an address stands only in what the checker runs and in erased positions (LUS2035) | `constant.rs:252-262` (`Allocated`), `closed.rs:316` | `tests/constants/checker_memory.lus` (`leaked`, LUS2035) |
| 915-921: every token the checker's computation gives stands only there (LUS2018); a value counted outside the computation is judged as a `constant` | `constant.rs:162-174`; `log.rs` `leaves_the_checker` (not read) | `tests/constants/checker_memory.lus` (`checker_heap`, LUS2018) |
| 922-938: views, `retype`, `bytes_of`, pieces of an address, reads and writes through a view, stuck bytes, `freeze_bytes` | `equation.rs:26-39` (`freeze_bytes`, a field named by an equation); `values/src/value.rs:773` | `tests/constants/checker_memory_bytes.lus` |

**Verdict: not read.** The evaluation of the checker's memory
(`evaluate.rs`, `equation.rs`) was read at its comments only; the
tests show each item but the limit of memory.

### `values.md#constants-and-keys/functions-the-checker-runs`

| Case (values.md) | Code | Probe |
|---|---|---|
| 940-941: a function whose result type is `constant U` runs in the checker at every call, with its memory | `count/src/constant.rs:20-28` (the value of its call judged where it leaves the checker's memory); `conversion/src/checked.rs` (not read) | `tests/constants/checker_memory.lus` |
| 941-943: each binder of class `linear` or `free` is a `constant`, written or not, and no key | the binders of such a function are constants (`is_constant`, `constant.rs:475`) | `values-constants-and-keys-functions-the-checker-runs.lus`: `square(n = x)` with `x` a parameter is **LUS2030 and LUS2029 on the same term**; a key given a variable gives LUS2030 alone (`tests/constants/keys_errors.lus`). `closed.rs:80-88` says a part that met a fault is not computed, so one error says it; here two do |
| 943: its body is no code that runs | — | — |
| 943-945: a call writes no constant of its caller and gives a value form, so it stands on any path | `closed.rs:26-29` (module comment) | same probe (`on_a_path`) accepted |
| 945-946: its result stands as its value form where code uses it | as `constant` | `tests/constants/` |
| 955-957: a definition at the top level, a declared function, or a local function a block binds by name; a local one names no local (LUS2018), decided at its end | `checker/src/functions.rs:274` (LUS2018 for a kind beside `constant U`), `checker/src/local.rs:303` (a local one names no local); not read | same probe: a lambda with result `constant u64` is LUS2018; `tests/constants/checker_function_local.lus` |
| 957-958: a function whose result is a type is the checker's already | — | — |

**Verdict: partial.** A variable of the program given to a binder of a
function the checker runs is reported twice, LUS2029 and LUS2030, where
the rule (and `closed.rs`'s own comment) has one error.

## memory.md

### `memory.md#addresses`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 5-13: an address is a value of `Pointer(T)`, the role `Pointer`; one word, `free` whatever `T` | the role's table row `Table::Address` (`checker/src/definition.rs:1228`), its layout `.Scalar(.Address, 8, 8)` (`conversion/src/layout.rs:868`) | — |
| 16-17: a `Pointer` gives no right: a read or a write asks an access | the rules of a cell (`typing/src/cells.rs`) | `tests/memory/` |
| 17-20: an allocation and an offset; two cells with a size of two allocations are at two addresses; a cell of no size is at any address, so `bounded`, `apart`, `expose` ask `sized` | `conversion/src/addresses.rs:157-234` (`allocation`, `of_two_allocations`); the `sized` premise is in `memory.lus`. **`of_two_allocations` answers apart whatever the size**; its readers are the relation of tokens (`checker_tokens/src/relation.rs:97-151`), where apart means no cell in common, which holds of an empty cell too, and not decided equality of numbers (`checker_search/src/equality.rs` does not call it) | not probed |
| 22-24: every step stays inside its allocation; what an address is of is read off its root | `addresses.rs:157-162` (steps walked to the root) | — |
| 24-30: the cell of a local with an address, each cell of static memory, a value in read-only data, are allocations; two of two such are apart; two constants may share an address | `addresses.rs:163-205` (`Frame`, `Static`, `ReadOnly`), :223-234 (`ReadOnly` against `ReadOnly` not apart) | `tests/memory/` (`addresses`) |
| 31-33: any other root: not known, told apart by the search | `addresses.rs:177-182` (none) | — |
| 35-36: an address outlives its cell | no code: nothing ends an address | — |
| 38: there is no `+` on a `Pointer` | `checker/src/operators.rs` (an operator at a type that is no number) | `memory-addresses.lus`: `p + 1` LUS2016 |
| 38-43: `0 < a` and `a + size(T) < 2^64` of every `Pointer` that runs; known where decided arithmetic reads its number: `held_bounded` | the role `held_bounded` of `bytes.lus:392` read by decided arithmetic (not read) | `memory-addresses.lus` (`positive`: `0 < natural(address(at = p))` by `_`) accepted |
| 43-64: a `Pointer` is made by these forms and no other; `pack`, `unpack`, `to_bytes` make none; `at_cell` and `at_offset` are erased | the library's declarations: each form is an external or a step with its premise | — |

**Verdict: whole** for what has code. The list of the forms that make a
`Pointer` is the library's: no check of the compiler says "no other".

### `memory.md#a-cell-and-its-content`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 68-71: a cell is an allocation of `memory.lus`, a local with an address, static memory, and each field or element of a record or array in a cell | the rules of a cell (`typing/src/cells.rs`, `field_address`, `cut`) | `tests/memory/` |
| 71-77: its content is a `Content(T)`, the role | `memory.lus` | — |
| 79-80: a `T` where a `Content(T)` is expected is its `.Initialized`; so is a constructor of `T` or a call whose type only that place fixes | `checker/src/expression.rs:46-48` (`initialized`; read at its comment) | `tests/memory/` |
| 81-82: `.Uninitialized` stands in types, in `[.Uninitialized; n]` and for a field written into a cell, never as a value in the program (LUS2024) | `checker_tokens/src/called.rs:578` (named by `rules.md`; not read) | `tests/memory/` (`a-cell-and-its-content`, two programs) |
| 83-86: a content is full when `.Initialized(v)` and no array in `v` has a cell not full; `Full` decided by the checker | decided arithmetic (`proofs.md`); `rules.md` already shows two readers of "full" (`memory.md#access`) | — |

**Verdict: not read** for 79-82: the places were named, not read.

### `memory.md#records`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 225-227: for a type of one constructor and a tuple, `v.field` names a field at any depth, where the constructor is visible | `typing/src/forms.rs:1133-1187` (`projection`), :853-879 (`record_or_refuse`); visibility LUS4022 at `checker/src/records.rs:127,272` (not read) | `memory-records.lus` |
| 227-228: a quotient has no path | `matching.rs:996-1001` (a class is no record) | `tests/equality/quotients_errors.lus:20` (LUS2011) |
| 228-231: a value of several constructors is taken apart by a binding or `match`; in branch `.C`, `v.f` names a field of `.C` | `record_or_refuse` (a `type` whose indices leave one constructor); the refinement | `memory-records.lus`: `t.n` on `Two` LUS2011; inside the branch `.A` accepted |
| 233-234: the type of a field never reads an index; a path gives no equation of an index | `projection` (the field's type under the parameters and fields before it) | — |
| 238-241: `v.field` uses that path only; `v` alone every field; a `free` or `ghost` field read any number of times; each `linear` or `tracked` path used exactly once; branches agree path by path | `count/src/replay/uses.rs` (`whole_by_fields`; not read) | `memory-records.lus`: `h.a` and `h.b` each eaten, accepted; `h.b` left, LUS4001 naming `h.b` |
| 242-243: in branch `.C` the paths are counted in that branch | the count, not read | — |
| 244-247: `mutable v.field = e;` writes that path only; a whole use is the constructor of the fields as they are, checked in one go | `checker/src/writes.rs` (not read) | `memory-records.lus` (`written`) accepted |
| 249-252: in the core, projection of a tuple, a constructor, or under a cast; stuck on anything else | `projection`; evaluation | — |

**Verdict: not read** for the count of paths (`uses.rs`) and the write
of a path; the cases rest on the probe and tests.

### `memory.md#the-cells-of-the-fields`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 270-272: a field mentions a field or a parameter left out that occurs in its type, directly or through a field it mentions | `typing/src/cells.rs:505-533` (`mentioned_before`), `conversion/src/mentions.rs`; module comment :10-12 says "as written", the text "after evaluation with definitions folded" | not probed |
| 272-275: the cell of a field that mentions others is the some-type of what it mentions, in order, then the field | `cells.rs:910-925` (`FieldCell::Mentions`, a tuple of the mentioned binders then the field), :549-597 (`cell_stands`) | `tests/memory/` (`ArrayList`'s `buffer`) |
| 276-277: the mend checks the fields against each other | `cells.rs:1372-1442` (`mend_stands`; not read through) | — |
| 278-279: the cut of a cell of a some-type goes through to the fields of its value | `cells.rs:5-11` (the frame of a some-type: its parameters, then its value's fields) | — |

**Verdict: partial.** The text reads mentions "after evaluation with
definitions folded"; the code says "as written" (`cells.rs:12`). Not
probed.

### `memory.md#views`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 283-287: a field whose type mentions erased fields only is at the values the access or the shell states | `typing/src/cell_views.rs` (349 lines; not read) | `tests/memory/` (`views`) |
| 287-291: a view is valid while an access states it; a use of the viewed address where the cell holds a value packed at other values, or its access was cut, is LUS4018 | `checker_tokens/src/viewed.rs` (not read) | — |
| 291-292: a view costs nothing | the layout ignores erased parameters | — |
| 294-303: two moves: an empty cell at any `p`; a full cell at the parameters its content packs | `cell_views.rs` (the two moves, one rule, per `rules.md`) | — |
| 305-309: where `Pointer(F(p))` is asked of the address of a cell of a some-type, the address is viewed at the values unification finds; an access at `S` asked of a view back takes the view's access back | `viewed.rs` | — |

**Verdict: not read.**

### `memory.md#the-shell`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 313-315: `Shell(at, content, part, taken, kept)`, a `tracked` token of `memory.lus`, what remains when the fields are taken | `typing/src/cells.rs:749-770` (`shell_parts`: seven parts, the cell type and the family beside the text's five), :1109-1127 (`shell_stands`) | `tests/memory/` (`the-shell`) |
| 315-316: `content` is the content at the cut | `shell_stands` :1116 | — |
| 316-318: `taken` lists, in order, the `tracked` fields that came out whose type has more than one value | `cells.rs:949-955` (`single` by `one_value_type`), :1118-1125 | — |
| 318-320: `kept` is `.Some(n)` where a write started constructor `n` in an empty cell | `cells.rs:1276-1293` (`kept_constructor`) | not probed |
| 320-321: only the cut and the start make a shell, only the mend takes one | the rules of `cut` and `mend` alone write one (`Shell` is built in) | — |

**Verdict: whole.**

### `memory.md#the-cut`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 325: each field in order of declaration, then the shell | `typing/src/cells.rs:888-958` (`cut_pieces`) | `tests/memory/fields.lus` |
| 325-327: a token out of a cut is new: no shell names a token another cut gave or the program made | the pieces are the frame's new locals (`cut_pieces` :949-955); not checked against other shells | — |
| 327-330: a `tracked` field comes out as itself at part 1; below it only where its former has a `Fractional` instance, at `part_product(outer, inner)` | `cells.rs:940-948` (`part_position`, the instance of `Splits`, :1050-1067), :998-1038 (`is_part_product`) | `tests/tokens/fractional.lus` |
| 330-331: a content that holds another token is not cut below 1 (LUS4019) | the rules refuse it as `Wrong::Cut` (`cells.rs:946`), a fault of the compiler (`checker_report/src/blame.rs:244`, LUS9003); the user's LUS4019 is the search's, which must not propose it (`checker_tokens/src/pieces.rs`, not read) | `tests/judgments/splits_errors.lus` (LUS4019) |
| 331-333: an empty access is cut into empty accesses and no token | `cells.rs:937` (`value.is_none()`: no token) | — |
| 333-334: where the constructor is not visible there is no cut (LUS4022) | `checker/src/records.rs:127,272` (not read) | `tests/` |

The comment of `cut_pieces` (`cells.rs:885-887`) says a field that
mentions another is "not cut yet" (`CellType`); the body cuts it
(`FieldCell::Mentions`, :910-925). The comment is stale.

**Verdict: whole**, with the refusal below 1 left to the search.

### `memory.md#an-index`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 370-371: a record whose one constructor refines an index is cut and mended as any other | `cells.rs:229-290` (`frame`, `frame_from` with the constructor the indices leave) | `tests/memory/` (`an-index`) |
| 371-374: a content that is a variable nothing took apart is taken apart by a pattern binding where unification defines it; elsewhere the cut projects | `cells.rs:812-841` (`constructor_arguments`); the binding in the checker (not read) | — |
| 374-381: the second mend builds the constructor at the index its fields fix; an index left out is that one; another that does not convert is an equation the mend owes, decided, the content cast along it | `cells.rs:1372-1442` (`mend_stands`), :1455-1535 (`piece_mends`); not read through | — |
| 391-395: a token inside a content is used by following its path; a read of the whole moves the record out and puts its tokens in scope | the search (`checker_tokens/src/pieces.rs`; not read) | `library/array_list.lus` (`get`) |

**Verdict: not read** for the mend at an index.

### `memory.md#the-length-of-a-content`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 497-498: a binder for the content of an array is an erased array, never a bare `List(Content(T))` | the library's signatures | — |
| 498-500: a list given there owes that its length is `n`, never written; a term of `Array(T, n)` or a list of length `n` by computation needs none | `checker_search/src/contents.rs` (`length_step`; 569 lines, not read) | `tests/` (`the-length-of-a-content`) |
| 500-504: otherwise a goal of decided arithmetic, stepped by the library's rules over lists; a list no rule steps is an atom whose length a fact gives (LUS3001 where none does) | as above | — |
| 504: in a type, the facts in scope are the binders before it | as above | — |

**Verdict: not read.**

### `memory.md#layout`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 609-641: `layout(T)` of the prelude, the role `Layout`; its constructors | `conversion/src/layout.rs` (1690 lines; module comment :1-61 and the rows at :868, :1215 read) | — |
| 643-644: `layout` has no body; the checker computes it in conversion | `layout.rs:4-10` (read where a rule that compares opens the call, `equation.rs`) | `memory-layout.lus` |
| table: a fixed integer closed; `Byte`; `Pointer`, `Thread`; a function type that runs; `Array`; `Unaligned`; `ghost`/`tracked`, `Type`; a type of no constructor; a tuple or a record; several constructors | `layout.rs` rows (module comment :12-36) | `memory-layout.lus`: `layout(u64)`, `layout(Natural)` (ghost), `layout(Never)` for `free type { }` equal to the text's rows by `.Reflexivity`; `size(Pair)` of `(b: u8, n: u64)` is 16 |
| 664-678: a record is laid out where each field's layout is known; several constructors where three answers do not depend on variables | `layout.rs:27-36`; `built.rs` | `tests/memory/` (`layout`) |
| 678-680: stuck at a type variable, an integer of open sign or width, a stuck field, `Text`, a declared type the table does not hold, a type asked inside its own layout | `layout.rs:37-41`; the code adds a size of `2^64` bytes or more | `memory-layout.lus`: `size(Text) == 0` is LUS2001, `size(Text)` stays |
| 682-695: `rep(value)` | `conversion/src/rep.rs` (539 lines; not read) | — |

**Verdict: partial, by reading.** The table's rows were checked by
probes; `layout.rs` and `rep.rs` were read at their comments. The code
states one more case where `layout` is stuck (a size of `2^64` bytes or
more), which the text does not list.

### `memory.md#size-and-alignment`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 699-702: `size(T)` and `align(T)` are `size_of(layout(T))` and `align_of(layout(T))` | `library/memory.lus:69-70`, `prelude.lus:2641,2658` | — |
| 702-704: they compute where the layout does and are atoms where it is stuck: `Array(Byte, size(u64))` and `Array(Byte, 8)` are one type | definitions of the library over `layout` | `memory-layout.lus` (`one_type`) accepted |
| 704-706: `size(Array(T, n))` is above zero exactly when `n` and `size(T)` are, known for open `T` and `n` | decided arithmetic (not read) | `memory-layout.lus` (`open`: `Not(size(Array(T, n)) == 0)` from `0 < n` and `0 < size(T)`) accepted |

**Verdict: whole.**

### `memory.md#floats`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 711-721: `f32` and `f64`, one declared former of `floats.lus`, of class `free` | the library; the table row `Table::Float` (`checker/src/definition.rs:1230`) | — |
| 723-726: a float is its bits, `bits_of(x)`; a literal is `from_bits` of its bits | `checker/src/literals.rs:316-387` | `values-literals-floats.lus` |
| 728-734: each operation is an external, the precision a key found from an operand; it owes nothing; its result comes with an equation of its bits; IEEE-754 rounding | the library's declarations | — |
| 735-738: on literals each test and comparison computes; an operation of outcome `.Bits(n)` computes to the literal of `n`; one of `.Nan` is stuck in a `constant` (LUS2029) | `conversion/src/equation.rs` (a declared function computed on literals by its equation), `conversion/src/floats.rs` (not read) | `memory-floats.lus`: `0.1 + 0.2` has bits 4599075939470750516 by `.Reflexivity`; `0.0 / 0.0` given to a key is LUS2029 |

**Verdict: whole**, `conversion/src/floats.rs` not read.

### `memory.md#parts`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 773-783: `Part`, `ghost`, positive rationals as continued fractions; equal parts one value; constructors not exported | `library/memory.lus` | — |
| 783-784: a number where a `Part` is expected is a part | `checker/src/literals.rs:270-274` (`Numeric::Part`, `fraction_of`) | `tests/` (`parts`) |
| 784-786: the functions and orders are definitions over the top and bottom in lowest terms, decided by decided arithmetic | `conversion/src/reading.rs` (not read) | — |
| 786-788: `part_product(outer, inner)` is the part of a token held in a content at `outer` | `typing/src/cells.rs:1072-1103` (`is_part_product`, by the operation `Product` of `Known::Fraction`) | `tests/tokens/fractional.lus` |
| 788-789: any part reads; part 1 writes, moves out and ends a cell | the library's signatures (`Access(.., part = 1)`) | — |

**Verdict: whole** for what has code; the reading of parts by decided
arithmetic not read.

### `memory.md#rationals`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 794-800: `Rational` of `rationals.lus`, `ghost`, data; its functions read lowest terms | the library | — |
| 801-802: decided arithmetic decides what is linear over rationals; `rationals.lus` proves the rest | `conversion/src/reading.rs` (not read) | `tests/` (`rationals`) |

**Verdict: not read.** The case with code is decided arithmetic's,
which was not read.

### `memory.md#one-address-at-another-type`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 807-812: `retype` gives the same address at another type, no larger; no token, no instruction | `library/memory.lus:90`; `conversion/src/addresses.rs` (a step of an address, `Known::Retype`) | — |
| 814-817: its laws and nothing else are known: `retype_same`, `retype_retype`, `address_retype`, `offset_zero_is_retype` | the library's declarations | — |
| 817-819: the address of a field is never a `retype` of its record's, even at offset 0: an access at one is never one at the other | `checker_tokens/src/relation.rs` (two steps of different kinds; not read through); `checker_tokens/src/reinterpreted.rs` (not read) | not probed |

**Verdict: not read.**

### `memory.md#the-number-of-an-address`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 836-868: four functions of `memory.lus` | `library/memory.lus:1215` and after | — |
| 870-873: `address` exposes nothing; `with_address` moves within its allocation, no access at the result unless a law says | the library | — |
| 873-874: `expose` takes a token (rule 6); only a cell with a size is exposed | the `sized` premise; rule 6 by the type | — |
| 874-876: `from_exposed` is the only way from a number to an address | the library | — |
| 876-879: `==` on addresses compares numbers; `with_address_same`, `with_address_twice` | `checker/src/operators.rs` (not read) | `tests/memory/` (`the-number-of-an-address`) |
| 879-884: `placed` gives an access's address its alignment; `Aligned(T, at)` lets decided arithmetic decide the low bits | `checker_tokens/src/relation.rs` (named in `rules.md`; not read) | — |

**Verdict: not read.** The rule is the library's declarations; the
compiler's part (`placed`, the comparison) was not read.

### `memory.md#bytes`

| Case (memory.md) | Code | Probe |
|---|---|---|
| 886-892: `Byte`, one byte in the backend's table, `free`; no operator takes one | `checker/src/definition.rs:1227` (`Table::Byte`) | — |
| 894-899: `number`, `piece`, `value` | the library | — |
| 899-901: a byte nothing defined is `.Uninitialized` (LUS4005) | not found in the places named | not probed |
| 902-909: `to_bytes`, `content_bytes`, `from_bytes(valid)` | `checker_search/src/valid.rs` (`Valid`, `Kept`, LUS3005; 1851 lines, not read), `conversion/src/rep.rs` | `tests/memory/bytes.lus` |
| 910-915: `bytes_of` and `value_at`; an access to a cell is an access to its bytes | `checker_tokens/src/reinterpreted.rs` (not read) | `tests/memory/bytes.lus` |
| 916-919: `Aligned`; a narrower cell | the library | — |
| 920-922: only the eight pieces of one address are `Valid` at a `Pointer` | `valid.rs` | — |
| 923-928: `copy_bytes`, `freeze_bytes` | the library; `equation.rs` | `tests/constants/checker_memory_bytes.lus` |
| 929-931: `Unaligned(T)`, `pack`, `unpack` | `cells.rs:382-486` (a packed record's frame) | — |
| 932: a union is a cell of bytes | — | — |

**Verdict: not read.**

## tokens.md

### `tokens.md#a-look`

| Case (tokens.md) | Code | Probe |
|---|---|---|
| 495-497: a tracked function whose type gives back each token it takes at the type it took it, and gives nothing else counted, looks at its tokens | `count/src/looks.rs:66-124` (`looks`: tracked kind, each counted binder given back once by conversion, nothing else counted) | `tests/tokens/looks.lus` |
| 497-498: where code runs it is a call as any other | `looks.rs:6-10`; the count reads a look only where nothing runs | — |
| 498-499: where nothing runs it is a term, which takes none of its tokens | `count/src/replay/uses.rs:461-533` (`looked`: no use taken) | `tests/tokens/looks.lus` |
| 501-503: each token is a variable held in the program, at `tracked` or `linear`, or a field of one: not a binder held at `ghost` (LUS4021) | `uses.rs:481-500` (`LookedNotHeld`, LUS4021 by `checker_report/src/usage.rs:43`) | `tests/tokens/looks.lus` (`ghostly`) |
| 502-503: nor a value made where the look stands, which is bound first by a statement of its own | `uses.rs:482-484` (a token with no use: `LookedNotHeld`); `looks.rs:145-170` (`looked_in_hand`, which a proposer asks) | `tokens-a-look.lus`: written in a binding that runs, the call is no look and the probe could not reach the case |
| 504-505: each is another token: one token at two binders is one, LUS4001 | `uses.rs:501-514` (`LookedTwice`, a place within another) | `tests/tokens/looks.lus` (`twice`) |
| 505-507: they were in hand together at some point before the look: no use of one before the last came into scope (LUS4001, naming that use) | `uses.rs:517-532` (the point is the latest birth among them, or the look itself where it runs; an earlier use is `UsedTwice` with the first use named) | `tests/tokens/looks.lus` (`after_split`, `inside`) |
| 509-513: what else a look gives is held `ghost` or `free`; it stays true whatever happens to the tokens after | `looks.rs:120-124` (nothing else counted) | `tests/tokens/looks.lus` (`given_first`) |
| 527-529: the load of the tag of a `match` on an address is a look where code runs | `typing/src/tags.rs` (the tag read through a token, looked at and not taken) | `tests/` (`a-variant-in-a-cell`) |

**Verdict: whole.**

### `tokens.md#traits-and-instances`

The section before its first lead-in, 533-543.

| Case (tokens.md) | Code | Probe |
|---|---|---|
| 533-535: a trait is a `type` of one constructor, over the type it constrains, with no name | no code of its own: a `type` | `tokens-traits-and-instances.lus` (`Combine`) |
| 535-537: its relations and laws are `ghost` fields, left out and found; operations are fields of function type; a type it fixes is a field whose type is a sort | the rules of a constructor and of a binder left out | same probe (`same`, found) |
| 537-538: a relation field writes `-> proposition Type` | — | same probe (`Order`) accepted |
| 538-539: a trait with an operation that runs is a `free type`: in the program, its code addresses | the class of a `type` | — |
| 539-540: an instance is a value, `.(...)` where the trait is expected and `Order(u64).(...)` where nothing gives it | the rule of a constructor | same probe: `second: Combine(u64) = .(...)` accepted. **`first = Combine(u64).(join = function (a, b) { a }, ...)` at the top level with no written type is LUS9003** ("the checker wrote a term its own rules refuse: Malformed"); the smallest is `tokens-traits-and-instances-fault.lus`: `first = Wrap.Make(f = function (a) { a });`. With the type written, inside a function body, or with a named function in place of the lambda, it is accepted |
| 540-541: two instances at one type are two values; a call that names one runs that one | — | same probe: `first.join(a = 1, b = 2) == 1` and `second.join(a = 1, b = 2) == 2` by `.Reflexivity` |

**Verdict: whole**, with a fault of the compiler on a form the text
names (a constructor applied to a lambda as the whole value of a
top-level definition with no written type). The fault is not of this
rule's code, which is none: it is where the checker writes a top-level
value whose type it finds.
