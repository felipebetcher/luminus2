# Audit 7, the map again: theory.md, compilation.md, errors.md at `0023f25`

Only the rules that are not `whole` are listed. A program is under `m2/`
beside this file and is written as `tests/CLAUDE.md` says: with no mark it
must be accepted, and each `//~ ERROR` must be the only report on its
line. Every program was run with the built compiler, `luminus check --root
std=tests/std FILE`. The table gives what each one reports today.
`m2/syntax_reached/` is a test of several files, run with `--root app=app`.

| Rule | State | What is missing | Program | Mechanism |
|---|---|---|---|---|
| theory.md, Where marks are written: a mark that changes nothing changes no class, wherever it stands (`Option(ghost Natural)`, `-> free u64`) | part | Any holding mark that is not at the head of a binder or a result field is LUS2018, whatever it changes | `m2/marks_no_change.lus`: LUS2018 at L3 and L4 today | own |
| theory.md, Three kinds, *is tracked*: the `free` fields of the result, and a bare `free` result, are held at `ghost` | part | They are read as positions in the program | `m2/tracked_result.lus`: LUS4001 at L5 (twice) and L6 today | own |
| theory.md, rule 5: a type with exactly one constructor that can be built has that one value, for every value of it, erased too | part | Only a value in the program is read so. A `match` that runs on a ghost value of such a type is LUS4003 | `m2/rule5_one_buildable.lus`: LUS4003 at L8 today | 1.12 |
| theory.md, rule 5: a path that holds a value of a type with no constructor that can be built, or such a value in a field, has ended | none | A body with nothing in it where a value is expected is LUS2012, even after such a binder | `m2/rule5_path_ended.lus`: LUS2012 at L5 and L6 today | 1.12 |
| theory.md, rule 5: a value in the program whose type has no tag is taken apart only where at most one constructor fits (LUS4003) | none | A runtime `match` asks only whether the scrutinee is in the program, never whether its type has a tag | `m2/rule5_tagless.lus`: **accepted today**, LUS4003 owed at L9 | own |
| theory.md, What a type is made of: one walk reads every property, with its parts, its leaves and its cycles (least for the class, greatest for the judgments) | part | Each property has a walk of its own, seven in the kernel, with three rules for a type met again (`s1 f1`). The declarations of a former below are what a program can see | the two programs of the rows below | 1.2 |
| theory.md, What a type is made of: `#[polarity(T = p)]`, `p` one of `strict`, `positive`, `negative`, `unused`, on a declared former; a binder not named is mixed, positive in it for no property | none | No attribute. A declared former is read as positive in every argument, so a type through a former that is not positive is accepted | `m2/polarity.lus` (LUS0001 today: the attribute does not parse); `m2/positivity_declared.lus`: **accepted today**, LUS5004 owed at L4 | 1.2 |
| theory.md, What a type is made of: `#[property(objective, of_thread, one_value, plain)]` and `#[reaches(binder)]` state what holds of a declared former; a `free` or `linear` former gives data, `Objective` and `Splits` holding as of what the walk enters | none | No attribute. The properties of declared formers are a table of names (`judged_former`) | `m2/property.lus`: LUS1014 at L3 today | 1.2 |
| theory.md, The class: a field marked `tracked` over a `ghost type` whose fields may be used once makes the record used once | part | The binder is counted. A field of a `type` or a tuple marked so, and a result tuple of such fields, give `ghost` (`TypeClass::marked`) | `m2/tracked_ghost_field.lus`: `drop` and `tuple_drop` **accepted today**, LUS4001 owed at L5 and L6; `one_field` is LUS4001 at L7 and should pass | 1.2 |
| theory.md, Universes: a sort marked `lowest`, `lowest tracked Type`, holds no type at any depth (LUS2006) | none | The mark does not parse, and nothing puts a sort at the lowest level | `m2/lowest_sort.lus`: LUS0001 at L5 today. The library then writes the mark on `Invariant`'s `P` and `Trade`'s kept part | 1.16 |
| theory.md, Universes: the levels of a cell of static memory are levels of the program, LUS2006 over the whole program | none | No level of the program (kernel `CLAUDE.md`) | needs the role `static` (`memory.static`) in `tests/std/memory.lus`; then a static `List(Type)` cell read at two levels | own |
| theory.md, Conversion: a definition written `#[unfold_closed]` unfolds only on closed arguments, or against a value of another head | none | No attribute | `m2/unfold_closed.lus`: LUS1014 at L3 today. The library writes it on `bitwise` and `to_bytes` | 1.7 |
| theory.md, Equality: a type with a view `v` into a number system has `Equal(v(a), v(b))`, and the view is injective | part | The row is built for `FixedInteger` by name. No view is declared | needs the views `natural` and `integer` declared, with `integer_injective` and the range laws, then a program's own type with a view (a `Wrapping`) | 1.7 |
| theory.md, Arithmetic: two values of one number system, `Natural`, `Integer`, `Part` or `Rational`, convert where they are one linear form, by the operations the roles state | part | `Natural` only. At `Integer`, `Part` and `Rational`, `a + b` and `b + a` do not convert | `m2/number_systems.lus`: LUS2001 at L6, L7 and L8 today | 1.7 |
| theory.md, Rules of computation: `lhs` on patterns, a list among them | part | A list written in a left side is no pattern | `m2/rule_list_lhs.lus`: LUS2051 at L6 and LUS2001 at L7 today | own |
| theory.md, Rules of computation: a rule may take conditions; it is read by the decided procedures and never by conversion, its condition a hole where it is read | none | A parameter `lhs` does not name is LUS2051 | `m2/conditional_rule.lus`: LUS2051 at L6 and LUS3001 at L7 today | 1.8 |
| compilation.md, the opening: what runs is `free` or `linear` at the instance; what is erased is no code | none | code generation | `luminus_backend` is empty | own |
| compilation.md, Layout: the niche of an unsigned field is what its ghost fields leave, read by decided arithmetic (`f != 0`, `f == c`); a tuple takes niches as a record does | part | Only the four forms `NaturalLess`/`NaturalLessOrEqual` against a numeral, in a named `type` | `m2/niche.lus`: LUS2001 at L6 (`!= 0`) and L9 (a tuple) today; two bounds at L8 hold | own |
| compilation.md, Layout: a constructor is laid out only where it can be built (rule 5), at any depth | part | Only a field of a type with no constructor is read; a field of a type whose constructors are all never built is not | `m2/never_built_nested.lus`: LUS2001 at L7 today | 1.12 |
| compilation.md, Layout, the table: `Vector(sign, width, lanes)` | none | No row in `Table`, and no file the compiler reads declares `Vector` | needs `simd.lus` readable under `tests/std` | own |
| compilation.md, Layout: a some-type is laid out as a tuple of the parameters left out, erased, and the value | part | A bare former where a `Type` is expected is not read as its some-type, so the layout is never asked (syntax.md, Some value of a type) | `m2/some_type_layout.lus`: LUS2001 at L6 today | own |
| compilation.md, Layout: a binder in the program, or a call that needs a size, whose type has no layout is LUS6002 | none | `Code::NoLayout` is raised nowhere. A key count and `Pointer(Text)` are accepted, as the text says | `m2/no_layout.lus`: **accepted today**, LUS6002 owed at L6 to L9 | own |
| compilation.md, Instances: monomorphization, erasure at each instance, two instances that differ in a variable of the program are one, two lambdas of one source lambda are one code | none | code generation | `luminus_backend` is empty | own |
| compilation.md, Instances: a call whose type arguments erase a binder the callee hands to an external in the program, or matches on, is LUS6008 | none | Raised nowhere | `m2/instance_erases.lus`: **accepted today**, LUS6008 owed at L6 | own |
| compilation.md, Control | none | code generation | `luminus_backend` is empty | own |
| compilation.md, Values (with a value of `constant T` as its value form, and every function value in the C convention) | none | code generation | `luminus_backend` is empty | own |
| compilation.md, Symbols | none | code generation | `luminus_backend` is empty | own |
| compilation.md, Atomics | none | code generation | `luminus_backend` is empty | own |
| compilation.md, Declared functions: the table of instructions, the C calls, the C prototype, the C types of declared types, a function value as a C function pointer, the linker | none | code generation. The two forms the checker must accept already pass: a function value given to C, and a declared function as a value | `luminus_backend` is empty; `m2/c_crossing.lus` L5 to L12 pass today | own |
| compilation.md, Declared functions: an array (LUS6010) and a vector of another size (LUS6015) do not cross by value; a symbol has one C type (LUS6006) | none | Raised nowhere | `m2/c_crossing.lus`: **accepted today**, LUS6010 owed at L2 and LUS6006 at L4 | own |
| compilation.md, Declared functions: a declaration with `...`; a binder after it that C promotes is LUS6013 | none | A binder after `...` is not read | `m2/variadic.lus`: LUS9003 at L3 and L4 today; L3 should pass and L4 be LUS6013 | own |
| errors.md: an error names what the section of its rule says it shows | part | LUS2001 and LUS2015 have an empty message and no `data`; a mismatch shows neither side | no mark reads a message (`tests/CLAUDE.md`); `p/report/main.lus` L7 and L15 and `p/big_number.lus` show it with `--format json` | own |
| errors.md: a failed hole says what asked for it, a `_`, an operator, a loop's measure or a cast | none | One message for all | the same: `p/holes.lus` L3 and L4 give one message | own |
| errors.md, Terms: a term written to resolve where the error stands, with its module | none | No printer of a term of the core; messages quote the source (`as_written`, which gives the rule of a call bound in front) or show nothing | the same | own |
| errors.md, Terms: `luminus dump core` | none | No `dump` command | the command | own |
| errors.md, What a run reports: every syntax error of every file | part | A file with a syntax error reaches nothing, so a file only it reaches is not read | `m2/syntax_reached/main.lus` with `app/broken.lus`: the LUS0001 of `broken.lus` is missing today | own |
| errors.md, Fixes: `luminus check --fix` in rounds | none | No option; `FixRound` is used only by the runner of the tests | the command | own |
| errors.md, Limits: every budget is a setting of the run | part | The command line sets none, and the pivots of decided arithmetic and the merges of the closure are constants of the code | the command | 1.17 |
| errors.md, Limits: `#[budget(n)]` raises a definition's budgets, read by the checker and the kernel | none | Accepted and read by nothing (`attributes.rs`) | `m2/budget.lus`: LUS9002 today, after 34 s; LUS2001 owed at L9 | 1.17 |
| errors.md: a form the compiler does not build yet is LUS9004, naming its section | none | Such a form is LUS9003, the code of a fault | `m2/variadic.lus`: LUS9003 today. Its rule passes when every LUS9003 of "not built yet" is LUS9004 | 1.17 |

## Counts

The files hold 152 rules today:

| State | Rows |
|---|---|
| whole | 112 |
| part | 14 |
| none | 26 |

Seven of the `none` rows are code generation, one for each section of
`compilation.md` that needs it.

The rest of `map.md` stands where the rewrite left it. Moved out:
- the binding that may not end (to syntax.md);
- the `match` on an address;
- monomorphization, merged into Instances;
- `NaturalLessOrEqual`;
- the bound, merged into Limits;
- the opening's `constant`;
- LUS6004;
- "`Unit` left out" (to proofs.md).

Judged again as `whole`:
- `Unaligned(T)` and `Thread(R)`. `m2/unaligned.lus` passes with `--root std=library`; `tests/std` does not declare them.
- A declared function as a value, and a function value given to C (`m2/c_crossing.lus`).
- The refused entry of a module pattern, which binds to nothing and is listed as not checked. `m2/module_entry.lus` passes as marked.
- LUS1003 said once per cycle (tests/modules/cycles).
- A call bound in front written as the call as written (`front.rs` `as_written`).
- A wrong use of the command line exits with 2.
- The key and the top level in rule 6.
- The kinds of a declared function and of a type former.
- Where a tracked function is called.
- The tag clause and `Nest(T)` (tests/usage/classes.lus).

## Defects

Each is fixed before anything else is built.

- **A declared former is positive in every argument.**
  `m2/positivity_declared.lus`: `Bad = ghost type { Make(n: Neg(Self)) }`
  is accepted, so `Empty` can be proved with no hypothesis.
- **A runtime `match` on a value with no tag is accepted.**
  `m2/rule5_tagless.lus`: a `match` on `v: Vec(u64, n)` with two
  constructors that fit reads a tag that is not there.
- **A record whose field is marked `tracked` over a `ghost type` loses its
  token.** `m2/tracked_ghost_field.lus`: `drop` and `tuple_drop` leave a
  token list unused, with no error.
- **A binder with no layout is accepted.** `m2/no_layout.lus`: four types
  with no layout pass in the program (LUS6002).
- **An instance that erases a binder its body hands to C is accepted.**
  `m2/instance_erases.lus` (LUS6008).
- **An array by value and one symbol with two C types are accepted.**
  `m2/c_crossing.lus` L2 and L4 (LUS6010, LUS6006).
- **A declaration with `...` is LUS9003, an error the compiler gives of
  itself.** `m2/variadic.lus` L3 and L4.

A cost met on the way: comparing `grow(c)` with `double(grow(c))` at
`c = 16` takes 34 s to reach the bound of steps. At `c = 22` it takes 4 s.
So the bound is reached after a time that does not grow with the work
asked (`m2/budget.lus`, written at 16).
