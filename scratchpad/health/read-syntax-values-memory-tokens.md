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

(Written when the reading is done.)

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
