# Restrictions of `language.md`: removed, and kept in doubt

Five sessions rewrote `language.md` in parts (sections 0 to 2.5, 2.6 to
2.10, 2.11 to 3, 4.1 to 4.10, and 5 to 8). Each asked of every rule that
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
| LUS2018 (warning) | A mark that changes nothing: `tracked Heap`, `free u64`, `ghost Natural`, `ghost List(u64)` | The binder is held the same with or without the mark. Now the mark has no effect | 1.2 |
| LUS2018 (warning) | `tracked u64`, with "write `ghost u64`" | It was already read as `ghost u64`. Now it simply means that | 1.2 |
| LUS2018 | `linear` on a type of unknown class known to be used once, and `ghost` on `constant T` | Both only said "it says nothing". Now no effect | 1.2 |
| LUS2018 (warning) | In a `ghost function`, a used-once binder not written `ghost`; and `ghost function` on a function already erased | The binder is held at `ghost` either way | 1.2 |
| LUS2018 (warning) | `free function` and `linear function` | Neither states a kind: the function runs, and the mark reads as on any type. The rewrite had turned them into errors; the join made them follow 1.2 | 2.5 (join) |
| LUS1012 (warning) | A label nothing mentions | Style | 2.2 |
| LUS1009 | `public` on a forward declaration and its definition disagree | Now the name is `public` if either says so | 2.2 |
| LUS1015 | An empty `#[]` (warning), and an attribute written twice | Neither changes what is compiled | 2.2 |
| LUS2020 (warning) | `name = name` instead of `name`, and named entries out of order | Style. Named entries already ran in the order written | 2.3 |
| LUS2020 (warning) | An entry by position at a callee that takes names, by name at one that takes positions, or an implicit entry before the written ones | The call was already checked as written. Now it is read as if written the expected way (the join stated this, since the code had no rule left) | 2.3 (join) |
| LUS2020 | `.Yes()`, with "write `.Yes`" | Style | 2.3 |
| LUS2052 (warning) | An entry the checker would find, an entry equal to its default, and a `self` that writes a state the checker finds | Taste. The 2.14 case still raised the code after 2.3 dropped it; the join removed it | 2.3, 2.14 (join) |
| LUS2053 (warning) | `= _` on a binder nothing finds | Taste. The call reports LUS2002 where it matters | 2.3 |
| LUS2054 (warning) | A written binder that does not run, left out of a call or a lambda | The call was already checked as if the binder were `= _`. Now it simply is | 2.3 |
| none | A trailing comma in a constructor list, allowed or not by line breaks | Style | 2.1 |
| LUS2020 (warning) | `name = _` in a pattern | Taste. The entry just leaves the field out | 2.6 |
| LUS2026 (warning) | A catch-all that covers one constructor | Taste. The branch was taken as written | 2.6 |
| LUS2003 | A row that earlier rows already cover | Dead code runs nothing and risks nothing. It compiles to nothing. LUS2003 stays for a branch on a constructor that unification omits | 2.6 |
| none | More than one `as` on a pattern | The grammar nests `as`. Usage counting already stops a field from being used twice | 2.6 |
| LUS1011 | A `public` signature that mentions a private name, with its two exceptions | Encapsulation style. Values of types a file cannot name already flow, and constructor visibility still guards opening and building | 2.9 |
| none | `name = name` written out in a pattern on a module | Style | 2.9 |
| LUS2011 (warning) | `p.dereference.x` | Taste. It means `p.x`. LUS2011 stays for `.dereference` on what is no `Pointer` | 2.10 |
| none | The "convention" paragraph | Style guidance | 2.7 |
| LUS2046 (warning) | A second spelling of what an operator stands for: `natural_sum(a, b)` for `a + b`, `Less(a, b)` for `a < b` | Style. Both spellings are one term. The externals behind operators and the definitions behind comparisons, private only to serve this rule, are now public | 2.11, 2.12 |
| LUS2046 (warning) | Writing by hand the instance the table gives | Style | 4.7 |
| LUS2028 (warning) | A closed computation without `constant` | Taste. The computation runs where it stands, at no hidden cost | 2.15 |
| none | At the top level, a value of class `free` that is no value form and not written `constant` | Nothing runs at the top level: the checker computes the value either way. The join made 2.2 follow 2.15 | 2.2 (join) |
| LUS2020 | `(name = name)` instead of `(name)` in a tuple | Style | 2.13 |
| LUS2018 (warning) | `constant` on a value form, inside `constant`, on a ghost term, or on a binder of a function the checker runs | Style: the checker computes these already | 2.15 |
| LUS2018 | `ghost` on a key | Redundant and harmless. Now no effect | 2.15 |
| LUS2001 | An integer literal where a float is expected | The value is exact and no conversion runs. It is now the float of that number | 2.11 |
| LUS2041 | `main` named in a type | A mention in a type cannot run a second `main`. A call, `self` inside `main`, and its name as a value in code that runs stay LUS2041 | 4.2 |
| none | A call names `text` or `status` and nothing else | A found binder may always be named | 4.6 |
| none | "A fallback is not a library function", and "fix or constrain" | Guidance and style | 4.7 |
| none | Instances must be named `of_…` | Style. 2.9 keeps it as a convention the checker does not enforce | 4.7 |
| LUS0007 | Nesting deeper than 256 | An arbitrary parser limit, stated nowhere but the table | 8 |
| LUS6013 | A struct after `...` | Each target's convention says where it goes | 5 |
| LUS6013 | A token, an erased binder or a value of no size after `...` | These are erased anyway, as `_` already is | 5 |
| LUS6013, LUS0001 | No binder before `...` | C23 allows none, and the convention needs none. The join removed the same rule from the grammar | 5, 2.1 (join) |
| LUS6013 | What stands before `...`, and the result, must be scalars | Structs cross everywhere else | 5 |
| LUS9002 | Types nested 256 deep by value, and a value of more than 4,096 leaves outside a cell | Lowering limits. The second also contradicted section 5, which holds such values in memory | 8 |
| all warnings | The warning severity, `--deny-warnings`, and "a second spelling is a warning" | Every warning above went, so none was left. The join made section 8 say there are none | 8 (join) |
| LUS2043, LUS2044 | An `await` where no async body stops, and what may not live across an `await` | They went with `async`. They were not restrictions of their own | 2.5 |

Section 8 also dropped one ground for refusing a program: "a meaning the
writer could misread". That weakens the case for some rules in the next
table.

## Kept in doubt

Each row still refuses a program. A session could not tell which of the
three grounds it protects.

| What it refuses | Code | Section | The doubt |
|---|---|---|---|
| A `Blocking` stored in a field of a `type`, in the state given to `spawn`, in the content of an invariant or in the kept part of a `Trade` | LUS4025 | 4.8 (join) | Section 4 removed it: storing a `Blocking` touches no soundness, cost or termination. Section 0 relies on it: a signature says where a program may wait forever, and 4.2 gives one `Blocking` to each thread. A stored `Blocking` hides that wait behind another type. The join kept the restriction |
| Shadowing: a binding that takes a name already in scope | LUS2032 | 2.7, 2.1 | It looks like style, but 2.1 lists shadowing among what the language does not have |
| A parameter or an index that shares a name with a field of its `type` | LUS2037 | 2.4 | Only an ambiguity: both are reached by name. A rule of preference could settle it |
| A `match` on an `Exited` | LUS2042 | 2.6, 4.2 | `Exited` has no constructor, so the `match` is dead. It may guard only the discipline of giving an `Exited` back up to `main` |
| A module where a type or a value is asked: a module has no type | LUS1010 | 2.9 | A module is a telescope, so it could be a value of a dependent record. This may be a limit of an earlier compiler |
| Inside a started constructor, a write to an erased or `tracked` field, and an array field not given whole | LUS4002 | 2.10 | What it protects is unclear |
| A branch for a constructor that unification omits | LUS2003 | 2.6 | Its fields have no type to check against, so the branch may be meaningless rather than harmful |
| `inline` beside `noinline`, an unknown attribute, and an attribute before what is not a function that runs | LUS1015, LUS1014 | 2.2 | An attribute of compilation changes no meaning |
| A mark inside a larger type, or at the head of a result | LUS2018 | 1.2 | Unclear what it would break |
| `proposition` on a binder | LUS2018 | 1.2 | A binder already holds a proof as the class of its type says |
| A mark on a declaration (`external x: ghost u64`) | none | 2.2 | Unclear what it would break |
| `-> Frozen(at, _)`: a `_` in a result that is no tuple | none | 2.3 | The result has no field to add. Unclear whether this is more than a missing reading |
| `(e)` as a value, `()`, and chained comparisons | LUS0001 | 2.1 | Grammar choices; `{ e }` groups |
| In positivity, a stuck term other than a `match` that holds `Self` | LUS5004 | 2.4 | Conservative: it refuses some valid programs |
| `self` that names a `loop` from inside a lambda | LUS5002 | 2.5 | A lambda's body is never in tail position, but the case may be a limit of the compiler |
| A proposition of a call that several hypotheses answer with different propositions | LUS2002 | 2.3 | It keeps the choice determined, which is none of the three grounds |
| A branch body left empty where the hypotheses contradict; the program writes `match h { }` | none | 3.2 | The checker already decides the contradiction. It looks like style |
| `memory.static` anywhere but as the whole value of a top-level definition | LUS2029 | 2.15 | Each call makes one cell of static memory. Unclear whether a wider place would break that |
| A tuple or loop type that names a local held by two fields | LUS2002 | 2.13 | A limit of inference, not of the language. Unclear whether a choice is safe |
| A `linear` or `tracked` value whose constructor is not exported is never built by the search, even in its own file | LUS4018 | 4.6, 4.1 | It protects a module's own invariants, not clearly soundness |
| While an atomic invariant is open, pure steps such as `old + 1` and a `match` on a value | LUS4024 | 4.8 | Kept as soundness, as Iris does, but a pure step runs no instruction on memory |
| A vector crossing to C | LUS6015 | 5, 2.10 | The C conventions of both targets define how vectors pass. It may be only a gap in the backend |
| A code address crossing to C, and a declared C function used as a function value | LUS6011, LUS6014 | 5 | A small wrapper would bridge the two conventions, but that is code the program did not write |
| A declared `free Type` or `linear Type` that the backend's table does not hold, whether or not the program holds a value of it | LUS6009 | 2.2 | Only a value with bytes needs a layout |
| A `ghost function` written to run that handles a value with a size | LUS6001 | none | No rule ever raised it, before the rewrite or after, so the join dropped the row. What it meant is unclear |
| The rebinding of a local with no address to a value of another type, but for erased value parameters | LUS4016 | 2.10 | Raised by the join, not by a part. With no shadowing, it leaves no way to reuse a name at another type, and a local with no address has no cell to fit |
| The limits of the checker: a depth of 10,000, 10,000,000 calls for one definition, 10,000,000 steps of a `constant`, and the budgets of 3.1 | LUS9002, LUS9005, LUS9003 | 8, 2.15, 3.1 | Limits of the compiler, not of the language. A program that passes one is refused, though it may be valid |
