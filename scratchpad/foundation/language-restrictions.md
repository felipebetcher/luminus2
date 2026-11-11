# Restrictions of the language: removed, and the rows once in doubt

Five sessions rewrote the rules in parts, when they were one file,
`language.md`. Each asked of every rule that
refuses a program what it protects. Three grounds keep a restriction:

- **soundness**: what the checker guarantees holds;
- **no hidden cost**: what you read is what runs;
- **termination**: checking ends.

A restriction that protects none of these was removed. One the session
could not judge was kept and listed. A later check of the joined document
settled the places where two parts disagreed, and is marked "join" below.
Four research sessions then judged the listed rows and the removed
warnings; the second table says where each ended.

The text before the rewrite is `git show fcec8b8:language.md`.

## Removed

Each row was a refusal or a warning. The program it named is now accepted
as written.

| Code | What it refused | Why it protected nothing | Section |
|---|---|---|---|
| LUS2018 (warning) | A mark that changes nothing: `tracked Heap`, `free u64`, `ghost Natural`, `ghost List(u64)` | The binder is held the same with or without the mark. Now the mark has no effect | [Where marks are written](../../language/theory.md#where-marks-are-written) |
| LUS2018 | `linear` on a type of unknown class known to be used once, and `ghost` on `constant T` | Both only said "it says nothing". Now no effect | [Where marks are written](../../language/theory.md#where-marks-are-written) |
| LUS2018 (warning) | `ghost function` on a function already erased | The function is erased either way | [Where marks are written](../../language/theory.md#where-marks-are-written) |
| LUS2018 (warning) | `free function` and `linear function` | Neither states a kind: the function runs, and the mark reads as on any type. The rewrite had turned them into errors; the join made them follow [Where marks are written](../../language/theory.md#where-marks-are-written) | [Functions](../../language/syntax.md#functions) (join) |
| LUS1012 (warning) | A label nothing mentions | Style | [Definitions](../../language/syntax.md#definitions) |
| LUS1009 | `public` on a forward declaration and its definition disagree | Now the name is `public` if either says so | [Definitions](../../language/syntax.md#definitions) |
| LUS1015 | An empty `#[]` (warning), and an attribute written twice | Neither changes what is compiled | [Definitions](../../language/syntax.md#definitions) |
| LUS2020 (warning) | `name = name` instead of `name`, and named entries out of order | Style. Named entries already ran in the order written | [Application](../../language/syntax.md#application) |
| LUS2020 (warning) | An entry by position at a callee that takes names, by name at one that takes positions, or an implicit entry before the written ones | The call was already checked as written. Now it is read as if written the expected way (the join stated this, since the code had no rule left) | [Application](../../language/syntax.md#application) (join) |
| LUS2020 | `.Yes()`, with "write `.Yes`" | Style | [Application](../../language/syntax.md#application) |
| LUS2052 (warning) | An entry the checker would find, an entry equal to its default, and a `self` that writes a state the checker finds | Taste. The [`loop`](../../language/values.md#loop) case still raised the code after [Application](../../language/syntax.md#application) dropped it; the join removed it | [Application](../../language/syntax.md#application), [`loop`](../../language/values.md#loop) (join) |
| LUS2054 (warning) | A written binder that does not run, left out of a call or a lambda | The call was already checked as if the binder were `= _`. Now it simply is | [Application](../../language/syntax.md#application) |
| none | A trailing comma in a constructor list, allowed or not by line breaks | Style | [Grammar](../../language/syntax.md#grammar) |
| LUS2020 (warning) | `name = _` in a pattern | Taste. The entry just leaves the field out | [`match`](../../language/syntax.md#match) |
| LUS2026 (warning) | A catch-all that covers one constructor | Taste. The branch was taken as written | [`match`](../../language/syntax.md#match) |
| LUS2003 | A row that earlier rows already cover | Dead code runs nothing and risks nothing. It compiles to nothing | [`match`](../../language/syntax.md#match) |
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
| LUS2043, LUS2044 | An `await` where no async body stops, and what may not live across an `await` | They went with `async`. They were not restrictions of their own | [Functions](../../language/syntax.md#functions) |

[Errors](../../language/errors.md) also dropped one ground for refusing a program: "a meaning the
writer could misread".

## Where the rows in doubt ended

The findings are Board files: names, syntax, marks and attributes
`f_duvxdzlcfy` (A); typing, proofs and termination `f_t38x8r02u0` (B);
memory, concurrency and backend `f_hq1x9l4kaq` (C); warnings `f_mlga8mlczr`
(W). The verdicts were reviewed before they were applied.

| Row | Code | Ended |
|---|---|---|
| A1 Shadowing | LUS2032 | Removed. A binding hides a name in scope to the end of its block; [Grammar](../../language/syntax.md#grammar) no longer lists shadowing as missing |
| A2 Rebinding a local with no address at another type | LUS4016 | Removed: a local with no address is a value, with no cell to fit. A loop's written variable has its type at the entry at every call and exit (LUS2001) |
| A3 A parameter or index named like a field | LUS2037 | Narrowed to value parameters and indices, which a some-type leaves out. A type parameter is never left out; a field of its name hides it |
| A4 A module as a value | LUS1010 | Kept. No program is lost: a tuple of the wanted fields is the same program. A module has no type: dependency order is not unique, and a written type breaks at each added `public` |
| A5 Attributes | LUS1014, LUS1015 | `inline` beside `noinline` kept: one written attribute would be false, and GCC and LLVM refuse the pair. An unknown name kept: ignored, a later name would change old programs. Narrowed: `cold` stands before an `external` function that runs; before a definition with no code an attribute of compilation has no effect |
| A6 A mark inside a larger type or at the head of a result | LUS2018 | Narrowed: a mark that changes nothing has no effect wherever it stands. One that changes a class stays refused there: `Option(ghost u64)` would run its payload or make `ghost u64` a type, and `-> ghost u64` would leave unsaid whether the body runs |
| A7 `proposition` on a binder | LUS2018 | Narrowed: no effect on a type that is a proposition. Kept on any other, for soundness: conversion skips arguments held as proofs, so `id(0)` and `id(1)` of `id = function (a: proposition Natural) -> Natural { a }` would prove `Equal(0, 1)` |
| A8 A mark on a declaration | none | Removed. The mark reads as on a binder, and the class it gives is judged as any declared value's |
| A9 `-> Frozen(at, _)` | none | Kept. `-> (frozen: Frozen(at, _))` is the same program, byte for byte. A bare result has no place beside it for the new binder: the result itself would stop being `Frozen` |
| A10 `(e)`, `()`, chained comparisons | LUS0001 | Kept. `(x)` is the one-field tuple; `()` is both `Unit` and `.Unit`; `a == b == c` has two typed readings in a type, and in code would be a hidden test |
| B1 Positivity: a stuck term other than a `match` | LUS5004 | Narrowed: an application or projection whose head is a stuck `match` is read inside each branch. A variable applied stays refused: `Mu(Negate)` proves `Empty` |
| B2 `self` of a `loop` inside a lambda | LUS5002 | Narrowed: `self` names no loop. A call of a loop's name stands at the end of its path in code that runs; where nothing runs it may stand where any call may, and comes back as a run of the loop from the current values |
| B3 Several hypotheses answer one proposition | LUS2002 | Removed: the innermost first, the next tried where a later proposition of the statement is left with no answer |
| B4 An empty branch body under contradicting hypotheses | none | Removed: it reads as `absurd()` |
| B5 A tuple or loop type naming a local held by two fields | LUS2002 | Narrowed: the type names the first field that holds the local at every exit, and gains an erased field with no name stating that each other one equals it |
| B6 A branch for a constructor that unification omits | LUS2003 | Removed: its fields are bound, its index equations are its hypotheses, and it is no code. The code left the table |
| B7 A `match` on an `Exited` | LUS2042 | Removed: the checker writes that `match` itself. The code left the table |
| B8 A `ghost function` written to run with a sized value | LUS6001 | No rule is missing: erasure and LUS4002 cover it |
| B9 Limits of the checker | LUS9002, LUS9005, LUS9003 | Narrowed: no number is of the language, every budget is finite, `#[budget(n)]` raises them for a definition and the checker and the kernel both read it, and no answer depends on a budget. [The search for tokens](../../language/tokens.md#the-search-for-tokens) no longer lets a candidate a budget left undecided be passed over |
| C1 `Blocking` stored | LUS4025 | Held: the design of `Blocking` is decided apart |
| C2 A started constructor: an erased or `tracked` field given, a cell of an array | LUS4002 | Removed, both parts. The array part was described wrongly: it refused a constructor started in a cell at an index, not an array field |
| C3 `memory.static` anywhere but a whole top-level value | LUS2029 | Kept. No program is lost: one named definition per cell. A call that is a term would give two whole accesses to one address |
| C4 A private token never built by the search | LUS4018 | Kept, for soundness at the trust boundary: a module's own externals may rest on its private token being made only where its code makes one |
| C5 Pure steps while an atomic invariant is open | LUS4024 | Narrowed: machine operations and a `match` on a value are allowed, since they commute with the open and the close. Calls that run, loops and reads and writes of cells stay refused |
| C6 A vector crossing to C | LUS6015 | Narrowed to vectors of other than 8 or 16 bytes: both C conventions define those two sizes |
| C7 A code address crossing to C; a C function as a value | LUS6011, LUS6014 | Kept, for soundness: Luminus code is `fastcc` or `tailcc`, C calls with `ccc` |
| C8 A declared type the backend's table lacks | LUS6009 | Removed at the declaration: such a type has no layout, as `Text`, and LUS6002 refuses a binder of it or a call that needs its size. The code left the table |
| W The warning mechanism | none | Restored, small: a warning always carries a fix that keeps the meaning; a run says the warnings of the files it names; `--deny-warnings` |
| W `tracked` on a `free` type; an unmarked binder of a type used once in a `ghost function` | LUS2057 | Restored as warnings, under a new code |
| W `= _` on a binder nothing finds | LUS2053 | Restored as a warning, narrowed to what no unification can overcome |
| W Every other removed warning | none | Out: taste, or a cost to detect |
