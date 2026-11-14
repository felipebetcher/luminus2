# Map of `language/proofs.md` at the head of `main` (0023f25)

Each row is a rule of the chapter as it stands now that is not `whole`.
The programs are in `p2/` and pass once the rule is built: accepted, or
refused at the line and code a `//~ ERROR` mark gives (`tests/CLAUDE.md`).
Each was run with the built compiler and
`--root std=tests/std`; today every one of them fails.
Older probes the evidence cites are in `p/`.

| Rule | State | What is missing | Program | Mechanism |
|---|---|---|---|---|
| Decided holes, **One constructor**: the hole is the constructor, its index equations decided, each field a hole | part | a record of goals is decided (p/record_goal.lus); a type of one constructor with an index is not (LUS2002), nor is `Full` (row below) | p2/one_constructor.lus | 1.9 |
| Decided holes, **Contradiction**: any contradiction decides a hole of any kind | part | an `Empty` hypothesis or an arithmetic refutation does not decide an `Equal` goal (LUS3002); a difference whose sides meet does not decide an arithmetic goal (LUS3001); no contradiction decides a judgment (LUS3007, LUS4019) | p2/contradiction.lus | 1.9 |
| Decided holes, **Cases**: every goal splits on a `match` stuck on a variable or a value, an equality too, an indexed type by the unification of `match` | part | only refutations (`Empty`, `Not(Equal)`) split, and only on a `type` with no index; an equality goal (LUS3002) and an arithmetic goal (LUS3001) do not | p2/cases.lus | 1.9 |
| Decided holes, **Disjunction**: a `type` whose constructors hold only goals, decided with every case negated together | part | `Lexicographic` is tried one case at a time and refuses a goal no single case proves (LUS3001); an `Or` of goals is not decided at all (LUS2002) | p2/disjunction.lus | 1.9 |
| Decided arithmetic, **Terms**: each operation of a number system read as that operation, whatever the body of the definition that plays it | part | the compiler reads the operations by their names (`Interpreted`, `Computed` in `luminus_kernel`), not by a role. The library declares no role | the attribute `#[role(…)]` on each operation of `Natural`, `Integer`, `Part` and `Rational` in the prelude, `memory.lus` and `rationals.lus` | 1.1, 1.7 |
| Decided arithmetic, **Terms**, views: a type read through a declared view with its injectivity and range | part | the compiler knows `natural` and `integer` by name and makes the facts by named lemmas (`decided.rs` `of_fixed_values`, `built_in`). `tests/std` lacks the two `not_differing_*` lemmas, so `Not(Not(Equal(x, y)))` fails under the runner's std | p2/views.lus; and the declaration of the views `natural` and `integer` with `integer_injective` and the range laws, in `fixed_integers.lus` | 1.7 |
| Decided arithmetic, **Terms**: a definition written `#[unfold_closed]` is read as conversion reads it | none | the attribute is refused (LUS1014); `bitwise` and `to_bytes` are held back by name | p2/unfold_closed.lus; and `#[unfold_closed]` on `bitwise` and `to_bytes` | 1.7, 1.19 |
| Decided arithmetic, **Outcomes**: a counterexample gives every atom a number, `m/n` for the rational sort, and names each hypothesis read; LUS3008 shows the product it breaks | part | only atoms that are named locals of the integer sort get a value; rationals and calls get none; no hypothesis is named; LUS3008 names no product (`decided.rs` `shown`) | a message: no test reads it. p/outcome.lus, p/outcome2.lus, p/outcome3.lus show today's text | own |
| **Contents**: the cells and lengths of lists brought to constructors by the rules of computation the library states, conditional ones among them | part | the steps are three tables keyed by the names of the prelude's list functions (`contents.rs`), with no rule of computation read and no condition; a list function the library adds has no step (`set_nth`, p/set_nth.lus) | the conditional rules of computation in `theory.md` read by the two procedures, and the prelude's list lemmas stated as such rules | 1.8 |
| **Contents**: where a condition is neither decided nor refuted, the goal is checked under each case | none | a step whose condition is open is not taken (`contents.rs`, `content_steps`) | p2/contents.lus | 1.8 |
| **Contents**, **`Full`**: a hole of `Full` is the constructor at `v` with `Filled(v)`; a rule of the library gives `Full` of a cell of filled cells; a split gives it on each side | part | `Full` holds only of a value whose type holds no array or of cells written out. A fact `Filled`, `Solid`, a value in hand, `[x; n]`, `update`, and a cell of filled cells are LUS4005, so `read_at` of a filled array at an open index is refused | p2/full.lus | 1.8, 1.9 |
| **Contents**, **`Filled`**: decided by looking at the type, then at the value, with the rules of the library over lists, a fact, or `held` | part | a hole of `Filled` is decided only where its type has one value; every other form is LUS2002, and an `.Uninitialized` cell is LUS3001 where the text gives LUS4005 | p2/filled.lus | 1.8 |
| **Contents**, **`Solid`**: decided where the type holds no array, at a `linear` type as at a `free` one | part | `Solid` of a `linear` type, and of one that holds an array, are LUS2002 | p2/filled.lus (`solid_linear`, `solid_array`) | 1.9 |
| Decided equality: two sides that convert are proved by `.Reflexivity` | part | a list literal against its constructors converts (`.Reflexivity` is accepted) but the hole refuses it (LUS3002) | p2/reflexive.lus | own |
| Decided equality: a later argument whose type mentions a differing position is cast along the equation and compared | none | such a position is held fixed (`equality.rs`: "a binder a later type or the result reads is fixed") | p2/dependent.lus | 1.5 |
| Decided equality, **Two procedures**: every equality between terms both see is shared, numbers inside terms named first; what constructors say of a hypothesis reaches the arithmetic | part | the closure gives the arithmetic only atom = atom and atom = closed value; `Equal(.Some(a), .Some(b + 1))` gives no `b < a` | p2/shared.lus | 1.5 |
| Decided equality, **Inversion**: a definition whose branches give distinct constructor heads is inverted | none | the closure inverts nothing: neither a program's own function nor `contents` | p2/inversion.lus | 1.5 |
| Decided equality: an equation of two erased arrays at `List(Content(T))` proves nothing at `Array(T, n)` | part | the refusal at `Array(T, n)` holds, but the equation cannot be written: the hypothesis is LUS2001. `equal_contents_give_equal_arrays` is not in `tests/std` | p2/arrays_as_lists.lus | own |
| Decided equality: LUS3002 shows the two normal forms and the first place they differ | part | the message says "at their heads" or "at argument k", with no normal form | a message: no test reads it | own |
| Decided equality, **Fixed arguments**: `at_cell(at, i)` and `at_cell(at, j)` the same by congruence where the arithmetic decides `i == j`; a range of a range brought into its array by the rules of `memory.lus` | none | an address is read by field steps alone (`addresses.rs`); `at_cell`, `at_offset` and the ranges are not in `tests/std`, and the library's own `memory.lus` stops at LUS4008 (`library/memory.lus:1694`) | `at_cell`, `at_offset` and the three laws of a range of a range, as rules of computation, in `tests/std/memory.lus` | 1.5, 1.8 |
| Decided equality, **Fixed arguments**: two addresses are apart where the closure holds `Not(Equal(p, q))`, from the facts of the tokens and the laws of apartness of `memory.lus` | part | apart by a fact in scope and by two fields of one record; no law of apartness exists to read, and cells and ranges of one array are never apart (`library/memory.lus:1833`, `:1876`, LUS4008) | the laws of apartness in `memory.lus`, proved in `model/` | 1.5 |
| **`NoSize`**: a judgment read off the type by the walk, a fact at a part, LUS3003 where it fails | part | `NoSize` is decided as the arithmetic goal `size_of(layout(T)) == 0`: a fact answers only its own `T`, never at a part or as a function type, and a failure is LUS3001. LUS3003 is raised nowhere | p2/nosize.lus | 1.2 |
| Equal types: a cast along any function, a variable or a stuck call included, at any depth of `Type` arguments | part | a cast is made only through a `type`, a declared former or a stuck call of a type former; `G(n)` to `G(m)` with `G` a parameter is LUS2001 | p2/casts.lus (`stuck_top`, `stuck_inner`) | 1.5 |
| Equal types: a cast along an equation decided by the arithmetic or the closure, of a value in code that runs | part | it is LUS4002 "an erased definition is used at runtime"; with a proof in scope it passes | p2/casts.lus (`decided_cast`, `closure_cast`) | own |
| `Valid`, **The hole**: a tag byte a `u8` of the scope, read by a `match` on `t == i`; a tag of several bytes one byte at a time | none | not read (`valid.rs`: "Not read yet: … a tag read from a `u8` of the scope") | p2/valid.lus (`tag_of_scope`, `tag_of_bytes`) | own |
| `Valid`, **The bytes of an array**: a value in hand at its own type is a value | none | an array in hand is not shown filled (LUS3005), the cause of the `Filled` row | p2/valid.lus (`own_array`) | 1.8 |
| `Valid`, **The bound of an address**: `address_as(of, T = T)` keeps the bound where `size(T)` is at most `size(U)` | part | refused (LUS3005, "not shown bounded"); an address in hand and one not in hand are read | p2/valid.lus (`narrower`) | own |
| `Valid`, **An empty cell over bytes**: `as_uninitialized` owes `whole` and no `Valid` | none | the moves over bytes are not read; `tests/std/bytes.lus` leaves them out | `as_uninitialized` and the moves over cells of `bytes.lus` in `tests/std` | own |
| `Valid`, **The number of a piece**: `value_piece`, and `freeze_bytes` leaves the number | part | `value_piece` is declared; `freeze_bytes` is not read | `freeze_bytes` of `bytes.lus` in `tests/std` | own |
| `Valid`, **`Plain`**: a judgment read off the type, a declared former by its declaration | none | no hole of `Plain` is decided (LUS2002) | p2/plain.lus; and `#[property(plain)]` on the integer types and `Byte` | 1.2, 1.19 |
| `Valid`, **The length**: bytes written out before the first stretch whose count is no number are read at their place | part | only a stretch `contents(numbers(values))` that is the whole list is read (`valid.rs`: "bytes written out before a stretch of numbers" not read) | p2/valid.lus (`prefixed`) | own |
| Depth: a declared former reaches what its declaration states | part | `Mask`, `Trade` and `Invariant` are read by name; `#[reaches]` is refused (LUS1014) | p2/depth.lus (`declared`); and `#[reaches(…)]` on `Mask` and `Trade` | 1.2, 1.19 |
| Depth: a bound that names a binder inside the type is never below a level, LUS3006 | part | refused, but as LUS3001 | p2/depth.lus (`inner`) | 1.2 |
| Depth: LUS3006 names the `Mask` reached and where | part | the message is generic | a message: no test reads it | own |
| `Splits`: a declared former of class `tracked` splits where it has a `Fractional` instance | part | the formers that split are listed by name in the kernel; `Fractional` is declared nowhere | `Fractional` in `memory.lus`, with an `#[instance]` for `Access`, `Allocation`, `Stake`, `Device` and `Seen` | 1.3, 1.6 |
| `Splits`: LUS4019 names the token | part | the message is generic | a message: no test reads it | own |
| `Objective`: a declared former of class `ghost` or `tracked` is objective as its declaration states | part | the objective formers are listed by name in the kernel; `#[property]` is refused (LUS1014) | p2/objective.lus; and `#[property(objective)]` on `Stake`, `At`, `Invariant`, `Permanent`, `Own`, `Allocation`, `Cell`, `SequentialCell`, `Wrote` and `Prophecy` | 1.2, 1.19 |
| `Objective`: LUS3007 names the token and where it stands | part | the message is generic | a message: no test reads it | own |

## Count

98 rules: **whole 60**, **part 29**, **none 9**.

The `whole` rules keep the evidence of `map.md`, or of the probe named
there. The rewrite left them as they were, or only reworded or linked
them. The rules that moved out (the walk, the class a tag gives, LUS4008,
`absurd()`, the layout of what has no byte, the budgets) belong to the
maps of their new chapters.

## Defects

Each comes before anything else is built.

- **The checker writes a term its own rules refuse (LUS9003).** `Full` of a
  cell of an array whose cells are `FilledCells` and whose index is below
  `length(cells)`: p2/defect_full_term.lus.
- **An error of the compiler itself (LUS9003), "does not read this after
  an operand yet".** Two reads of the two fields of one record in one
  tuple: p2/defect_after_operand.lus. It belongs to `memory.md`'s map; I
  met it while probing fixed arguments.

I found no program the compiler accepts that the text refuses. With
today's library, the leaves the text moves to declarations (`Objective`
and `Splits` of `Stake`, `Allocation` and the others) are accepted by name
and refused by the text until the library declares them. That is the
library behind, not a defect of the compiler.
