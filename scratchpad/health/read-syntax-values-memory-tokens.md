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
