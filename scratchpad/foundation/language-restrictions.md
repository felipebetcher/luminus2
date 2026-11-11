# Restrictions of the language: removed, and kept in doubt

Five sessions rewrote the rules in parts, when they were one file,
`language.md`. Each asked of every rule that
refuses a program what it protects. Three grounds keep a restriction:

- **soundness**: what the checker guarantees holds;
- **no hidden cost**: what you read is what runs;
- **termination**: checking ends.

A restriction that protects none of these was removed. One the session
could not judge was kept and listed. A later check of the joined document
settled the places where two parts disagreed, and is marked "join" below.

The text before the rewrite is `git show fcec8b8:language.md`.

## Removed

Each row was a refusal or a warning. The program it named is now accepted
as written.

| Code | What it refused | Why it protected nothing | Section |
|---|---|---|---|
| LUS2018 (warning) | A mark that changes nothing: `tracked Heap`, `free u64`, `ghost Natural`, `ghost List(u64)` | The binder is held the same with or without the mark. Now the mark has no effect | [Where marks are written](../../language/theory.md#where-marks-are-written) |
| LUS2018 (warning) | `tracked u64`, with "write `ghost u64`" | It was already read as `ghost u64`. Now it simply means that | [Where marks are written](../../language/theory.md#where-marks-are-written) |
| LUS2018 | `linear` on a type of unknown class known to be used once, and `ghost` on `constant T` | Both only said "it says nothing". Now no effect | [Where marks are written](../../language/theory.md#where-marks-are-written) |
| LUS2018 (warning) | In a `ghost function`, a used-once binder not written `ghost`; and `ghost function` on a function already erased | The binder is held at `ghost` either way | [Where marks are written](../../language/theory.md#where-marks-are-written) |
| LUS2018 (warning) | `free function` and `linear function` | Neither states a kind: the function runs, and the mark reads as on any type. The rewrite had turned them into errors; the join made them follow [Where marks are written](../../language/theory.md#where-marks-are-written) | [Functions](../../language/syntax.md#functions) (join) |
| LUS1012 (warning) | A label nothing mentions | Style | [Definitions](../../language/syntax.md#definitions) |
| LUS1009 | `public` on a forward declaration and its definition disagree | Now the name is `public` if either says so | [Definitions](../../language/syntax.md#definitions) |
| LUS1015 | An empty `#[]` (warning), and an attribute written twice | Neither changes what is compiled | [Definitions](../../language/syntax.md#definitions) |
| LUS2020 (warning) | `name = name` instead of `name`, and named entries out of order | Style. Named entries already ran in the order written | [Application](../../language/syntax.md#application) |
| LUS2020 (warning) | An entry by position at a callee that takes names, by name at one that takes positions, or an implicit entry before the written ones | The call was already checked as written. Now it is read as if written the expected way (the join stated this, since the code had no rule left) | [Application](../../language/syntax.md#application) (join) |
| LUS2020 | `.Yes()`, with "write `.Yes`" | Style | [Application](../../language/syntax.md#application) |
| LUS2052 (warning) | An entry the checker would find, an entry equal to its default, and a `self` that writes a state the checker finds | Taste. The [`loop`](../../language/values.md#loop) case still raised the code after [Application](../../language/syntax.md#application) dropped it; the join removed it | [Application](../../language/syntax.md#application), [`loop`](../../language/values.md#loop) (join) |
| LUS2053 (warning) | `= _` on a binder nothing finds | Taste. The call reports LUS2002 where it matters | [Application](../../language/syntax.md#application) |
| LUS2054 (warning) | A written binder that does not run, left out of a call or a lambda | The call was already checked as if the binder were `= _`. Now it simply is | [Application](../../language/syntax.md#application) |
| none | A trailing comma in a constructor list, allowed or not by line breaks | Style | [Grammar](../../language/syntax.md#grammar) |
| LUS2020 (warning) | `name = _` in a pattern | Taste. The entry just leaves the field out | [`match`](../../language/syntax.md#match) |
| LUS2026 (warning) | A catch-all that covers one constructor | Taste. The branch was taken as written | [`match`](../../language/syntax.md#match) |
| LUS2003 | A row that earlier rows already cover | Dead code runs nothing and risks nothing. It compiles to nothing. LUS2003 stays for a branch on a constructor that unification omits | [`match`](../../language/syntax.md#match) |
| none | More than one `as` on a pattern | The grammar nests `as`. Usage counting already stops a field from being used twice | [`match`](../../language/syntax.md#match) |
| LUS1011 | A `public` signature that mentions a private name, with its two exceptions | Encapsulation style. Values of types a file cannot name already flow, and constructor visibility still guards opening and building | [Modules and visibility](../../language/syntax.md#modules-and-visibility) |
| none | `name = name` written out in a pattern on a module | Style | [Modules and visibility](../../language/syntax.md#modules-and-visibility) |
| LUS2011 (warning) | `p.dereference.x` | Taste. It means `p.x`. LUS2011 stays for `.dereference` on what is no `Pointer` | [Cells and paths](../../language/memory.md) |
| none | The "convention" paragraph | Style guidance | [Blocks](../../language/syntax.md#blocks) |
| LUS2046 (warning) | A second spelling of what an operator stands for: `natural_sum(a, b)` for `a + b`, `Less(a, b)` for `a < b` | Style. Both spellings are one term. The externals behind operators and the definitions behind comparisons, private only to serve this rule, are now public | [Literals](../../language/values.md#literals), [Operators](../../language/values.md#operators) |
| LUS2046 (warning) | Writing by hand the instance the table gives | Style | [Traits and instances](../../language/tokens.md#traits-and-instances) |
| LUS2028 (warning) | A closed computation without `constant` | Taste. The computation runs where it stands, at no hidden cost | [Constants and keys](../../language/values.md#constants-and-keys) |
| none | At the top level, a value of class `free` that is no value form and not written `constant` | Nothing runs at the top level: the checker computes the value either way. The join made [Definitions](../../language/syntax.md#definitions) follow [Constants and keys](../../language/values.md#constants-and-keys) | [Definitions](../../language/syntax.md#definitions) (join) |
| LUS2020 | `(name = name)` instead of `(name)` in a tuple | Style | [Tuple types](../../language/syntax.md#tuple-types) |
| LUS2018 (warning) | `constant` on a value form, inside `constant`, on a ghost term, or on a binder of a function the checker runs | Style: the checker computes these already | [Constants and keys](../../language/values.md#constants-and-keys) |
| LUS2018 | `ghost` on a key | Redundant and harmless. Now no effect | [Constants and keys](../../language/values.md#constants-and-keys) |
| LUS2001 | An integer literal where a float is expected | The value is exact and no conversion runs. It is now the float of that number | [Literals](../../language/values.md#literals) |
| LUS2041 | `main` named in a type | A mention in a type cannot run a second `main`. A call, `self` inside `main`, and its name as a value in code that runs stay LUS2041 | [The tokens of the library](../../language/library.md#the-tokens-of-the-library) |
| none | A call names `text` or `status` and nothing else | A found binder may always be named | [The search for tokens](../../language/tokens.md#the-search-for-tokens) |
| none | "A fallback is not a library function", and "fix or constrain" | Guidance and style | [Traits and instances](../../language/tokens.md#traits-and-instances) |
| none | Instances must be named `of_…` | Style. [Modules and visibility](../../language/syntax.md#modules-and-visibility) keeps it as a convention the checker does not enforce | [Traits and instances](../../language/tokens.md#traits-and-instances) |
| LUS0007 | Nesting deeper than 256 | An arbitrary parser limit, stated nowhere but the table | [Errors](../../language/errors.md) |
| LUS6013 | A struct after `...` | Each target's convention says where it goes | [Compilation](../../language/compilation.md) |
| LUS6013 | A token, an erased binder or a value of no size after `...` | These are erased anyway, as `_` already is | [Compilation](../../language/compilation.md) |
| LUS6013, LUS0001 | No binder before `...` | C23 allows none, and the convention needs none. The join removed the same rule from the grammar | [Compilation](../../language/compilation.md), [Grammar](../../language/syntax.md#grammar) (join) |
| LUS6013 | What stands before `...`, and the result, must be scalars | Structs cross everywhere else | [Compilation](../../language/compilation.md) |
| LUS9002 | Types nested 256 deep by value, and a value of more than 4,096 leaves outside a cell | Lowering limits. The second also contradicted [Compilation](../../language/compilation.md), which holds such values in memory | [Errors](../../language/errors.md) |
| all warnings | The warning severity, `--deny-warnings`, and "a second spelling is a warning" | Every warning above went, so none was left. The join made [Errors](../../language/errors.md) say there are none | 8 (join) |
| LUS2043, LUS2044 | An `await` where no async body stops, and what may not live across an `await` | They went with `async`. They were not restrictions of their own | [Functions](../../language/syntax.md#functions) |

[Errors](../../language/errors.md) also dropped one ground for refusing a program: "a meaning the
writer could misread". That weakens the case for some rules in the next
table.

## Kept in doubt

Each row still refuses a program. A session could not tell which of the
three grounds it protects.

| What it refuses | Code | Section | The doubt |
|---|---|---|---|
| A `Blocking` stored in a field of a `type`, in the state given to `spawn`, in the content of an invariant or in the kept part of a `Trade` | LUS4025 | [Invariants](../../language/concurrency.md#invariants) (join) | The part on resources removed it: storing a `Blocking` touches no soundness, cost or termination. [Principle](../../language/README.md#principle) relies on it: a signature says where a program may wait forever, and [The tokens of the library](../../language/library.md#the-tokens-of-the-library) gives one `Blocking` to each thread. A stored `Blocking` hides that wait behind another type. The join kept the restriction |
| Shadowing: a binding that takes a name already in scope | LUS2032 | [Blocks](../../language/syntax.md#blocks), [Grammar](../../language/syntax.md#grammar) | It looks like style, but [Grammar](../../language/syntax.md#grammar) lists shadowing among what the language does not have |
| A parameter or an index that shares a name with a field of its `type` | LUS2037 | [Inductive types](../../language/syntax.md#inductive-types) | Only an ambiguity: both are reached by name. A rule of preference could settle it |
| A `match` on an `Exited` | LUS2042 | [`match`](../../language/syntax.md#match), [The tokens of the library](../../language/library.md#the-tokens-of-the-library) | `Exited` has no constructor, so the `match` is dead. It may guard only the discipline of giving an `Exited` back up to `main` |
| A module where a type or a value is asked: a module has no type | LUS1010 | [Modules and visibility](../../language/syntax.md#modules-and-visibility) | A module is a telescope, so it could be a value of a dependent record. This may be a limit of an earlier compiler |
| Inside a started constructor, a write to an erased or `tracked` field, and an array field not given whole | LUS4002 | [Cells and paths](../../language/memory.md) | What it protects is unclear |
| A branch for a constructor that unification omits | LUS2003 | [`match`](../../language/syntax.md#match) | Its fields have no type to check against, so the branch may be meaningless rather than harmful |
| `inline` beside `noinline`, an unknown attribute, and an attribute before what is not a function that runs | LUS1015, LUS1014 | [Definitions](../../language/syntax.md#definitions) | An attribute of compilation changes no meaning |
| A mark inside a larger type, or at the head of a result | LUS2018 | [Where marks are written](../../language/theory.md#where-marks-are-written) | Unclear what it would break |
| `proposition` on a binder | LUS2018 | [Where marks are written](../../language/theory.md#where-marks-are-written) | A binder already holds a proof as the class of its type says |
| A mark on a declaration (`external x: ghost u64`) | none | [Definitions](../../language/syntax.md#definitions) | Unclear what it would break |
| `-> Frozen(at, _)`: a `_` in a result that is no tuple | none | [Application](../../language/syntax.md#application) | The result has no field to add. Unclear whether this is more than a missing reading |
| `(e)` as a value, `()`, and chained comparisons | LUS0001 | [Grammar](../../language/syntax.md#grammar) | Grammar choices; `{ e }` groups |
| In positivity, a stuck term other than a `match` that holds `Self` | LUS5004 | [Inductive types](../../language/syntax.md#inductive-types) | Conservative: it refuses some valid programs |
| `self` that names a `loop` from inside a lambda | LUS5002 | [Functions](../../language/syntax.md#functions) | A lambda's body is never in tail position, but the case may be a limit of the compiler |
| A proposition of a call that several hypotheses answer with different propositions | LUS2002 | [Application](../../language/syntax.md#application) | It keeps the choice determined, which is none of the three grounds |
| A branch body left empty where the hypotheses contradict; the program writes `match h { }` | none | [Decided equality](../../language/proofs.md#decided-equality) | The checker already decides the contradiction. It looks like style |
| `memory.static` anywhere but as the whole value of a top-level definition | LUS2029 | [Constants and keys](../../language/values.md#constants-and-keys) | Each call makes one cell of static memory. Unclear whether a wider place would break that |
| A tuple or loop type that names a local held by two fields | LUS2002 | [Tuple types](../../language/syntax.md#tuple-types) | A limit of inference, not of the language. Unclear whether a choice is safe |
| A `linear` or `tracked` value whose constructor is not exported is never built by the search, even in its own file | LUS4018 | [The search for tokens](../../language/tokens.md#the-search-for-tokens), [Private constructors](../../language/tokens.md#private-constructors) | It protects a module's own invariants, not clearly soundness |
| While an atomic invariant is open, pure steps such as `old + 1` and a `match` on a value | LUS4024 | [Invariants](../../language/concurrency.md#invariants) | Kept as soundness, as Iris does, but a pure step runs no instruction on memory |
| A vector crossing to C | LUS6015 | [Compilation](../../language/compilation.md), [Cells and paths](../../language/memory.md) | The C conventions of both targets define how vectors pass. It may be only a gap in the backend |
| A code address crossing to C, and a declared C function used as a function value | LUS6011, LUS6014 | [Compilation](../../language/compilation.md) | A small wrapper would bridge the two conventions, but that is code the program did not write |
| A declared `free Type` or `linear Type` that the backend's table does not hold, whether or not the program holds a value of it | LUS6009 | [Definitions](../../language/syntax.md#definitions) | Only a value with bytes needs a layout |
| A `ghost function` written to run that handles a value with a size | LUS6001 | none | No rule ever raised it, before the rewrite or after, so the join dropped the row. What it meant is unclear |
| The rebinding of a local with no address to a value of another type, but for erased value parameters | LUS4016 | [Cells and paths](../../language/memory.md) | Raised by the join, not by a part. With no shadowing, it leaves no way to reuse a name at another type, and a local with no address has no cell to fit |
| The limits of the checker: a depth of 10,000, 10,000,000 calls for one definition, 10,000,000 steps of a `constant`, and the budgets of [Decided arithmetic](../../language/proofs.md#decided-arithmetic) | LUS9002, LUS9005, LUS9003 | [Errors](../../language/errors.md), [Constants and keys](../../language/values.md#constants-and-keys), [Decided arithmetic](../../language/proofs.md#decided-arithmetic) | Limits of the compiler, not of the language. A program that passes one is refused, though it may be valid |
