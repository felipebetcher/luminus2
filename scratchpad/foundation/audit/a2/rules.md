# Audit 2, second pass: the rules of `syntax.md`, Functions to Tuple types

The rules are those of `map.md`, with three statements split off rows that
bundle them: the refused entry of a pattern on a module, the place of LUS1003,
and `_` on a scrutinee. That gives 152 rules. A row below is a rule that is not
**keep**. Probes are under `p/`, run with `run.sh`.

Sureness: **high** means the text and a program settle it. **medium** means the
argument holds and one question is open, which the row names. **low** means it
is a judgment to weigh.

## Rules that are not keep

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| Functions, forms: `function (binders) { body }` with no `->` is a function with no value; `function (patterns) { body }` is a lambda | unclear | Say that `function () { body }` with no expected type is a function with no value | With no binder, the two forms are the same text. The compiler reads it as a lambda, so `f = function () { };` is LUS2002 (p/fn_empty_binders.lus). `library/array_list.lus:798` writes `step = function () { }` where a type is expected, so only the case with no expected type is open. | high |
| Functions, **A function with no value**: "without `->`, gives the prelude's `Unit` and states that it runs, whatever its binders" | unclear | State which wins where an erased function type is expected | theory.md, Three kinds of function: "Where a function type is expected, a function that writes no kind mark has the kind of that type, whether its binders are written or not". So `function (x: u64) { }` where `ghost function (x: u64) -> Unit` is expected is erased by one rule and runs by the other. Taking the kind of the expected type is the general rule; "states that it runs" should apply only where nothing is expected. | medium |
| Functions: a function whose result is a type is a type former: unfolded, an erased callee, in types only | duplicate | Keep in theory.md, Three kinds of function ("is erased when … its result is a type") | The same classification is stated twice. Unfolding is conversion's, and "erased" is the kinds' rule. | high |
| Functions, **The class of a function type**: `free` and `linear` before `function` state no kind | duplicate | Keep in theory.md, Where marks are written ("before `function` states its kind") and say there that only `ghost`/`tracked` do | One rule of marks, stated in two chapters | medium |
| Functions, **Tracked functions**: called from a function that runs or a tracked one | duplicate | Keep in theory.md, Three kinds of function and rule 6 | theory.md: "is tracked … Nothing in its body runs (rule 6)" | high |
| Functions, **Tracked functions**: calls no action that runs (LUS4021) | duplicate | Keep in theory.md rule 6 ("In a tracked function a call of an action that runs is LUS4021") | Word for word the same rule, with the same code | high |
| Functions, **The result**: a bare parameter name after `->` is a field of that name and type | duplicate | Keep here; drop the restatements in Grammar ("A result.") and Tuple types ("A result.") | Stated three times, and LUS2036 for a bare entry naming no parameter is stated twice | high |
| Functions, **A function with no value**: no prelude, no `->` is LUS1004 | duplicate | Keep in Modules, "a name of the library that a form stands for" | Modules lists the same case ("the `Unit` of a function with no `->`") | high |
| Functions, **Lambdas**: a lambda that runs captures erased variables only | duplicate | Keep here; tokens.md, Lambdas, should only refer to it | tokens.md restates "A lambda that runs captures erased variables only, and no lambda captures a fact that is not objective" | high |
| Functions, **`self` in a lambda**: a loop's name called in a lambda that runs is LUS5002 | duplicate | Keep in values.md, `loop` ("A call anywhere else … inside a lambda … is LUS5002") | Same rule, same code | high |
| Functions, **Recursion**: a function that calls itself ends structurally, on a fuel or by a measure | duplicate | Keep in Termination | It is the Termination section in one line | high |
| Functions, **Recursion**: a tracked function ends, whatever it calls | duplicate | Keep in theory.md, Three kinds ("it ends ([Termination])") and Termination, May not end (LUS5003 in a tracked function) | It is stated three times | high |
| Functions, **Recursion**: a function written in a body is closed over erased variables only (LUS4004) | duplicate | Keep in Lambdas, which should say "a lambda or a local function" | The code's own name says it covers both: "a lambda or a local function captures a runtime variable". | high |
| `match`, **Unification**: the rules "in the order they are tried", and "of two variables, the one bound later is solved" | how, not what | Keep as written | The order decides what is left when an equation is stuck, so it decides which branches are needed (LUS2014) and which hypotheses a branch has. A program can observe it. Agda fixes the same order (Cockx 2017) for the same reason. Which of two variables is solved is not observable: both are equal by conversion inside the branch. | medium |
| `match`, **A known value** and **Unification**: "a closed `Natural` counts as `.Zero` or `.Successor`" | duplicate | Keep in values.md, `Natural` ("`3` is `.Successor(.Successor(.Successor(.Zero)))`") | It follows from values.md. A closed `Integer` already reads as its constructor by computation, with no clause of its own (p/rules_closed_integer.lus is accepted). | high |
| `match`: "a body left empty there is `absurd()`" | duplicate | Keep in Blocks, beside LUS2012 | Blocks states the same exception ("except where the hypotheses in scope contradict, where the block is `absurd()`"). Neither is built (p/fn_unit2.lus). | high |
| `match`, **The hypotheses of a branch**: "A file that knows no `Equal` or `Empty` has none" | by name | Covered by the library's declared names (proposal 2) | It names the prelude's `Equal` and `Empty` and depends on which file the run has | medium |
| `match`, **A path that gives an `Exited`**: its end is never reached, even where it holds one in a field | by name | The end of a path whose value is of a type with no constructor, or holds such a value in a field, is never reached | `library/effects.lus:119` declares `Exited = tracked type { }`, a type with no constructor. No value of such a type exists, so a path that holds one has ended. That is the property; the name adds nothing. rustc treats a call that returns an uninhabited type the same way (code after it is unreachable). compilation.md already says that a constructor with a field of a type of no constructor "is never built". The one cost: an external declared to give such a type promises never to return, which syntax.md, Definitions, already says of `exit`. | medium |
| `match`, **Tokens**: the first branch that falls through fixes the tokens; a token one branch leaves and another does not is LUS4023 | duplicate | Keep here; tokens.md, Where paths meet, should only refer to it | tokens.md restates it with the same code | high |
| `match`, **Tokens**: the parts that differ open "as the carried type of a loop opens them", then restated | duplicate | Keep the procedure once, in values.md, The carried type (Parts, Shared); the `match` refers to it | The architecture already treats a meeting and a loop exit as one mechanism (`meetings.rs`). Two texts of one procedure drift. | high |
| `match`, **Tokens**: "Paths meet only at a `match` the program writes: a token left unused at the end of a block is the usage error of Blocks (LUS4001)" | unclear | Drop the sentence; tokens leave a block as Blocks says | Blocks, The end of a block, says: "A token in scope at `}` leaves as a token of the outside scope or in the value of the block, as from a branch". The first reading makes a token that an inner block binds LUS4001; the second makes it leave. The compiler follows the first: p/block_token_leaves.lus gives LUS4018 after `inner: u64 = { kept = p; 1 }`. Leaving is right. A block is a branch with one path, so the meeting rule applies with no comparison at all. | high |
| `match`, **Tokens**: the `Effects` keeps what each branch did; its trace after is `append(did, done)` | by name | Move to library.md, The trace (which already says how `did` is read for a `match`) and state it there once | It names `Effects` and `append`. library.md describes the same `did` of a `match`, so it is also a duplicate. | medium |
| `match`, **Tokens**: a local the branches rebind takes "the type the first falling-through branch leaves (others differ: LUS2001)" | duplicate | Drop; Blocks, Writes, already fixes it | Writes: "it rebinds the name … to a value of the type of the local it hides (LUS2001 otherwise)". Every branch's write already has the type of the local, so no branch has a type to pick. | high |
| `match`, **Patterns**: not `ghost`: by name; `ghost`: positional | duplicate | Keep in Application (written and implicit binders) | "A pattern takes its form … as a call does": Application holds the rule. Application also reads entries written the other way "as if written so", so the split by class refuses nothing. | high |
| `match`, **Patterns**: a `linear` field left out of a scrutinee that is no name is a usage error | special case | Drop; Blocks, The end of a block: "A value used once with nowhere to go is LUS4001" | The field has nowhere to go: it is the general rule applied to one place. p/match_as_linear.lus gives LUS4001, the general code. | high |
| `match`, **Patterns**: "`_` needs the scrutinee held at `ghost` or `free`" | special case | Drop; it is the same general usage rule | A catch-all `_` drops the scrutinee. Dropping a value used once is LUS4001 (p/match_patterns.lus `dropped`: LUS4001). | high |
| `match`, **Patterns**: an erased field left out with a goal form is a hypothesis; a `Frozen`, `Invariant`, `Permanent` or `Exposed` is a candidate | duplicate | Keep once, in Blocks, beside what a call leaves with no name (see the row "by name" below) | Blocks states the same two cases for a call as a statement, and tokens.md states the four names a third time | high |
| `match`, **Rows**: "the checker writes a tree that tests, at each step, the first place in reading order where the first possible row has a constructor" | how, not what | Keep: it is observable | A program sees it: whether a row is reached on two paths, and so checked once with only what both paths share (LUS2056), depends on the tree. Agda's case trees split in the same order. Agda flags clauses that do not hold by definition (`--exact-split`); Luminus accepts the program instead, which is the wider choice. | medium |
| Blocks, **Bindings**: a binding written `ghost` whose value is a call that is no term is LUS4021 | duplicate | Keep in theory.md rule 6 ("never in a type, a `ghost` binding or an erased function (LUS4021)") | Same rule, same code | high |
| Blocks, **Bindings**: "A binding written `ghost` whose value may not end still runs" | unclear | A binding written `ghost` is erased; what may not end in it is LUS5003. A binding not written `ghost` runs whatever its class, as now. | It contradicts the sentence before it in Blocks: "Written `ghost`, the value is an erased position, where nothing runs or is counted". It also contradicts Termination: "A mention of it … in an erased position … is LUS5003". The compiler says LUS5003 (p/block_marks.lus). Dafny requires ghost code to terminate and F*'s `GTot` is total, since erased code that never ends proves anything. A program that wants the loop to run drops the `ghost`: `never: Empty = loop … unbounded { … }` already stands (p/term_may_not_end.lus). | high |
| Blocks, **Bindings**: a call as a statement puts each `tracked` field and each fact in scope with no name: a goal form is a hypothesis, "a `Frozen`, `Invariant`, `Permanent` or `Exposed` is a candidate" | by name | A fact a statement leaves with no name stays in scope; its readers find it by its type: decided arithmetic a goal form, the search a fact the library declares searchable | The four are `external … -> ghost Type` in `library/memory.lus` and `library/invariant.lus`. A name list fails for the next such fact of the library. The property is Iris's `Persistent`: a fact that may be used any number of times. Being `ghost` alone is not enough, since a `ghost Natural` must not answer a search. So the library has to state the property, with one mark on the former (proposal 2). | medium |
| Blocks, **A call that is no term**: its name is "the call as written: its tokens without comments, one space …" | how, not what | Move to errors.md, Terms | Only messages see it: the name cannot be written, and no test reads a message (`tests/CLAUDE.md`) | high |
| Blocks, **The end of a block**: a token in scope at `}` leaves as a token outside or in the value | unclear | Keep this one, and drop the sentence of `match`, Tokens (row above) | The same contradiction, seen from this side. The compiler does not do this one (p/block_token_leaves.lus). | high |
| Termination, **Structural**: a `loop` and a function written in a body get a measure the checker infers; "No list shows … `self(n / 2)` … these pass a fuel" | special case | Infer the measure for every recursive definition, top level and cycles included, where no list goes down; LUS5005 where none does | The same recursion by a half is accepted written in a body and refused at the top level (p/rules_measure.lus: LUS5001 only for `top`). Nothing about a top-level function makes an inferred fuel unsound: it is not part of the type there either, and "a fuel from a closed number computes", so the function unfolds where the measure is closed, exactly as with a written fuel. Lean 4 infers lexicographic measures for top-level definitions (GuessLex, `decreasing_by`). Agda and Idris accept `merge` by size change. Open question: the extra cost of searching a measure at each failing top-level cycle, which LUS5001 now avoids. | medium |
| Termination, **Fuel**: `Accessible`, `every_natural_is_accessible`, `lexicographic_pairs_are_accessible`, `Lexicographic` and what each proves | by name | Keep the language rule ("a written fuel is a parameter with a default, part of the type"); move what the lemmas prove to the prelude, beside them | It documents library definitions in syntax.md. Its example writes `NaturalLess`, which is not `public` (`library/prelude.lus:497`), so the example does not check as written. That the checker knows `Accessible` is proposal 2. | medium |
| Modules, **public**: a value that holds tokens is opened only where its constructor is visible (LUS4022); a field path likewise | duplicate | Keep in tokens.md, The search for tokens; memory.md and here refer to it | LUS4022 is stated in three chapters | medium |
| Modules: "The checker knows `Natural`, `Equal` and `Accessible` by their declarations in `std.prelude`"; "the operators are sugar for `std.fixed_integers`" | by name | The library declares which of its definitions the language reads: one mark on the declaration, read wherever the declaration is | This is the principle of the project: "Nothing is handled by the name of a thing of the library". The compiler already works from declarations: "A block states which of its members they are, and the kernel checks the shape each rule reads" (architecture.md). Agda states these with `{-# BUILTIN NATURAL ℕ #-}`, Rust with `#[lang = "…"]`, and Rocq with `Register … as core.eq.type`. The Lean kernel knows `Nat` by name, so the fixed-name choice has precedent, but it ties the language to one file. | medium |
| Modules: a library name that a form stands for (`Unit`, an operator's external, the fuel, `Pointer`, `List`, `cast`), absent from the run, is LUS1004 naming the form | by name | The same declared marks as the row above: a form whose mark no declaration carries is LUS1004 naming the form | One mechanism then covers this list, the `Equal`/`Empty` of hypotheses, the four searchable facts and `Exited`. Today each is a name in the text. | medium |
| Modules: "A root name that is also a prelude name is the root at the head of a path and the prelude's name elsewhere" | no gain | A root named as a `public` name of the prelude is LUS1013 | The rule lets a user's root break the library. With a root `Natural`, `tests/std/fixed_integers.lus` fails: its `Natural.Successor` reads the root (LUS1002 at fixed_integers.lus:94 and :97, run of `p/modules` with `--root Natural=…`). That follows from this rule, since roots are a scope outside every file, std's included. Refusing such a root costs a program nothing it would write: a root can be named anything else. | high |
| Modules, A pattern on a module: "An entry that is refused still binds its name, to nothing, so what mentions it is not checked" | how, not what | Move to errors.md, What a run reports ("not checked: …") | It is error recovery: it changes only what is reported after an error | high |
| Modules, The graph: LUS1003 "is said once for each cycle, where the first of its modules by path writes the path to the next, and lists the modules along it" | how, not what | Move to errors.md | Only the report sees it (its place and text). The rule is "modules that reach one another are LUS1003". | high |
| Modules, Seeing and naming: "Errors print a definition with its module, `bx.Secret`" | duplicate | Keep in errors.md, Terms, which states it in full (bare, behind the module's name, or behind the whole path) | The two texts differ in detail: errors.md's is the full rule | high |
| Modules, **Names**: whole words, and the library's patterns, "which the checker does not enforce" | how, not what | Move to library.md (or the library's own `CLAUDE.md`) | No program can observe it: it says so itself | high |
| Tuple types, **A result**: a bare entry only after `->` | duplicate | Keep in Functions, The result | Third statement of one rule | high |
| Tuple types, **Values**: implicit iff `= _`/`= e`; by name where not `ghost`, by position where `ghost` | duplicate | Keep in Application; keep here only "a body with no value leaves every field out" and "the type from the expected type" | Application holds it and reads entries written the other way as if written so | high |
| Tuple types, **Layout** and **One field**: the fields in the program, in order; `(x: T)` has the layout of `x` | duplicate | Keep in compilation.md, Layout ("A tuple is the same") | A C struct of one field has the layout of the field, so the One field clause follows. Keep "is not `T`" here: it is about types. | high |
| Tuple types, **A some-type** is a tuple type | duplicate | Keep in Application, Some value of a type | Stated in both, and its rules are there | medium |
| Tuple types, **A tuple with no type to take**: where several fields hold a local, an erased field states each equals the first | no gain | Name the first field that holds it at every exit, and add no field. A program that wants the equation declares the type. | It refuses nothing either way, but it is machinery for a shape that is rare and readable by a declaration. The text's own example is not built (p/tuple_made2.lus: LUS4002). Lean and Agda infer no Σ type from a pair at all, so leaving this to a declaration is already wider than they are. | low |
| Tuple types, **One entry**: "`(name)` … binds that field of a tuple of any length …; a field that does not exist is LUS2011" | unclear | Keep it: a one-entry `(name)` always names a field, LUS2011 where none has the name; Application's positional fallback applies where entries are several | Application says: "a bare name is the binder of its name where that binder is written and no entry gave it, and an entry by position otherwise". By that, `(d) = three` binds the first field, and the compiler does so silently (p/tuple_one_entry.lus). The fallback exists for positional calls such as `nth(items, index, in_bounds)`. With one entry it only turns a typo into a wrong binding. Rust refuses a struct pattern field that does not exist. | high |
| Tuple types, **One entry**: any other `(e)` in a value is the grouping error, LUS0001 | duplicate | Keep in Grammar (`(`) | Same rule; Grammar states it where the parser decides it | high |

## What is missing

| What | Why it is needed |
|---|---|
| What `function () { body }` is where nothing is expected | Both forms of Functions read it (row above) |
| A code for a lambda binder that is a refutable pattern | Lambdas: "each entry is a name or an irrefutable pattern"; the text gives no code for the other case |
| Where a block that is a branch, or an inner block, lets a token out when a local named it | The rule of the end of a block speaks of "a token in scope", and the compiler lets out only those with no name. One sentence settles that a name changes nothing. |

## Counts

Of 152 rules: **keep 102**, **duplicate 26**, **unclear 6**, **by name 7**,
**how, not what 6**, **special case 3**, **no gain 2**.

## Proposals, most removed or merged first

1. **One statement per rule.** Delete the 26 duplicates where the table says.
   Most are between syntax.md and theory.md (the kinds of function, rule 6),
   values.md (loop meetings, LUS5002), tokens.md (lambdas, meetings, LUS4022),
   compilation.md (layout) and errors.md (terms).
2. **Declared names in place of names in the text.** One mark on a library
   declaration says which form the language reads it for: `Natural`, `Equal`,
   `Empty`, `Unit`, `Accessible`, `List`, `Pointer`, `cast`, the externals of
   the operators, `Effects`/`append`, and the searchable facts (`Frozen`,
   `Invariant`, `Permanent`, `Exposed`). This merges 7 by-name rules and the
   LUS1004 list into one, as Agda's `BUILTIN`, Rust's lang items and Rocq's
   `Register` do.
3. **`Exited` becomes any type with no constructor.** A path that holds a
   value of an uninhabited type has ended. This removes a by-name rule and
   generalises it, as rustc does.
4. **One measure rule.** Infer the measure for every recursive definition,
   not only loops and local functions. This removes the split and the
   "these pass a fuel" list (Lean's GuessLex, size change in Agda and Idris).
5. **Tokens leave a block.** Drop "a token left unused at the end of a block
   is LUS4001" from `match`, Tokens. The end of a block is a meeting with
   one path.
6. **A `ghost` binding is erased.** What may not end in it is LUS5003. Drop
   "still runs", which contradicts the rest of Blocks and Termination.
7. **A one-entry `(name)` names a field, or is LUS2011.** The positional
   fallback applies only where entries are several.
8. **Drop the two usage rules that `_` and a left-out linear field repeat.**
   The general rule of a value used once with nowhere to go covers both.
9. **Refuse a root named as a public prelude name (LUS1013).** Today such a
   root breaks the library's own files.
10. **Move what only diagnostics see to errors.md.** That is the name of a
    call bound in front, the refused entry, and the place of LUS1003. Move
    the naming patterns to library.md.
11. **Settle the two readings of a function with no `->`.** Say what
    `function () { }` is with no expected type, and which kind wins where an
    erased function type is expected.
12. **Drop the equality field of a tuple with several holders** (low
    certainty).
