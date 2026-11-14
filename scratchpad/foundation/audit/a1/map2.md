# Map 2: `language/syntax.md`, Grammar to Inductive types, at `0023f25`

The rows are the rules of the text at the head of `main`. A row is either kept from `map.md` or judged again where the rule changed, moved in, or is new. Programs are in `p2/` and follow the marks of `tests/CLAUDE.md`: each passes once its rule is built. They were run with `luminus check --root std=tests/std`. Where a row needs a declaration the library does not have yet, the row names it. The probes that show a changed or new rule is already whole are in `p2/whole/`.

Rules that moved out of this part belong to the maps of their new chapters. They are listed after the table.

| Rule | State | What is missing | Program | Mechanism |
|---|---|---|---|---|
| Grammar, `attr ::= name [ ( arg, ... ) ]`: an argument of an attribute may be by name | part | The parser takes only expressions: `T = strict` and `unit = lemma` are LUS0001. | p2/attribute_polarity.lus, p2/attribute_log.lus | own |
| Grammar, `.`: `.break` stands only after the name of a loop | part | After any other operand it is LUS9003, "does not read this after an operand yet". The text gives no code; the program assumes LUS0001. | p2/break_not_loop.lus | own |
| Grammar, `function`: `)` then `{` is a lambda where a function type is expected, and otherwise a function with no parameter and no value | part | Where nothing is expected, `function () { }` is LUS2002, "nothing gives the type of this function". | p2/function_no_value.lus | own |
| Grammar, `...`: one entry of the binder list of an external's whole function type | part | The refusals hold, but the allowed form is LUS9003, "does not read this binder yet". | p2/variadic.lus | own |
| Grammar, Messages: a syntax error says "found `t`, expected ..." | part | The list after "expected" can be empty, as for `a < b < c`. | No program, since tests read no message. A test of `luminus_syntax` that the list is never empty. Shown by `p/g/comparisons_chain.lus`. | own |
| Grammar, Tokens: a number is a literal of Literals: decimal, hexadecimal or a float | part | `0x4000_1000` is LUS0001. Decimal numbers and floats are read. | p2/hex_literal.lus | own |
| Definitions: a label after the word names an outer one | part | A `function` label is bound. A `type` label is not (see Inductive types). | p2/type_label.lus | own |
| Definitions: `self` and the labels are in scope in the body only, not in the parameters or the result type | part | The result type holds (LUS1004). `self` in a parameter's default is LUS9003, "does not read `self` outside the function of a definition yet", where it should be LUS1004. | p2/self_in_default.lus | own |
| Definitions: a forward declaration may be completed by a definition that writes its type, which must convert with it (LUS2001) | part | A definition without a type completes it. `a: u64; a: u64 = 2;` gives LUS1006 and LUS1007. | p2/forward_typed.lus | own |
| Attributes: `inline`, `noinline`, `cold`, `instance` and `unfold_closed` take no arguments; `inline` beside `noinline` is LUS1015 | none | `attributes.rs` passes `inline`, `noinline` and `cold` with any arguments, and with each other. | p2/attribute_arguments.lus | own |
| Attributes: each attribute stands only where its entry says; anywhere else is LUS1015 | part | Only `tagged` is checked. `#[inline]` before a `type`, a value or an `external`, and `#[budget]` before an `external`, are accepted. | p2/attribute_misplaced.lus | own |
| Attributes: `budget(n)`, `n` above zero, multiplies each budget of the run for the definition | none | Never read: no check of `n` and no effect on the budgets. | p2/attribute_arguments.lus (`budget(0)`, `budget`). Its effect: a definition that passes a budget of the run and checks under `#[budget(n)]`. | 1.17 |
| Attributes: what `inline`, `noinline` and `cold` do to the code | none | No backend: `luminus_backend/src/lib.rs` is empty. | No program, since `check` builds no code. Seen in the output of `luminus build`. | own |
| Attributes: `role(name)`, only in a file under the root `std` | none | LUS1014. | p2/attribute_role.lus (LUS1015 outside `std`). Each role of decision 1.1 is declared in `std`. | 1.1 |
| Attributes: `instance`, before an instance of a trait at a former, in the module of the trait or of the former | none | LUS1014. | p2/attribute_instance.lus | 1.6 |
| Attributes: `unfold_closed`, before a definition of a `function` | none | LUS1014. | p2/attribute_unfold_closed.lus | 1.7 |
| Attributes: `polarity(T = p, ...)` before an `external` that gives a sort | none | LUS0001 (an argument by name), then LUS1014. | p2/attribute_polarity.lus | 1.2 |
| Attributes: `property(p, ...)` before an `external` that gives a sort | none | LUS1014. | p2/attribute_property.lus | 1.2 |
| Attributes: `reaches(binder)` before an `external` that gives a sort | none | LUS1014. | p2/attribute_reaches.lus | 1.2 |
| Attributes: `log(binder, operation, grows, unit = lemma, associative = lemma)` before a former of class `tracked`, each lemma checked by its type | none | LUS0001 (arguments by name), then LUS1014. | p2/attribute_log.lus | 1.10 |
| Declarations: a C symbol is letters, digits and `_`, not first a digit, else LUS0001 | none | Nothing checks the symbol. | p2/symbol_bad.lus | own |
| Declared values: a declared value of class `ghost` is an erased constant, assumed as every declaration is, `Empty` included | part | `external stop: Empty;` is LUS2031. Every other false ghost declaration is accepted. | p2/declared_empty_value.lus | own |
| Application, One order; Names at a callee that runs: entries stand in the order of the declaration at every callee and in patterns, a name never moves an entry, and one before an entry declared earlier is LUS2058; at a counted callee each written binder is named, `name = e` or the bare `name` of a variable of that name, and an unnamed entry is LUS2059 (no fix where it is the bare name of another binder); at an erased callee entries are read by place and may be named in place; a pattern follows its constructor; a lambda names its binders freely, in order | part | An erased callee reads by place, a lambda names freely, and entries by name are accepted. Neither code exists: at a counted callee, entries by name in any order, entries with no name, and a bare name of another binder (read as that binder) are all accepted, in a pattern too. | p2/bare_names_one_reading.lus | own |
| Application, A proposition left out: no key, class `ghost`, stated of values (a `type` or declared former with a value parameter or index, a `type` with no constructor, a function type to one) | part | A `proposition` type and a declared former of sort `ghost Type` are answered. A `ghost` `type` with an index that is not marked `proposition`, and `type { }`, are LUS2002 with LUS2053. | p2/prop_unmarked.lus | own |
| Application, A proposition left out: one whose type holds an unknown is answered by the hypotheses that unify, innermost first, the next tried | none | LUS2002 on the unknown. | p2/prop_unknown.lus | own |
| Application, A written log where one is found: a function whose result writes known entries of a log stands where the entries are asked to be found, wrapped in a lambda | none | No wrapping: LUS2008. No former declares a log yet. | p2/written_log.lus. Needs `#[log(done, append, front, unit = …, associative = …)]` on `Effects` in `effects.lus`, and `effects.lus` in `tests/std`. | 1.10 |
| Application, Some value of a type: a `Pointer` over a some-type points to the value only | none | `Pointer(Counted)`, with `Counted` a former of a value parameter, is LUS2001. | p2/some_pointer.lus | own |
| Application, Some value of a type: where an access states `.Initialized(value)`, the address is also a `Pointer` of the full type at the parameters `value` packs | none | It cannot be written while the row above refuses `Pointer(Counted)`. | p2/some_pointer.lus first; then an access `Access(at, .Initialized(v))` with `at: Pointer(Counted)` given where `Pointer(Counted(.Zero))` is asked | own |
| Application, Unification: an unknown applied to distinct bound variables is solved | part | Under the binder `m` of a function type, `F(m)` against `.Successor(m)` is LUS2002. | p2/unify_pattern.lus | own |
| Application, Unification: a function defined by `match` whose branches give distinct constructor heads is inverted | none | `Is(code(?b))` against `Is(.Successor(.Zero))` is LUS2002. | p2/inversion.lus | 1.5 |
| Application, Holes: the LUS2021 message gives the value unification would, "write `head` here" | part | The message is always "a value of the program is asked here: write it". | No program, since tests read no message. A test of the message. Shown by `p/c/hole_runtime_msg.lus`. | own |
| Application, Messages: a type printed as written; where both sides print the same, the first argument that differs, by name (LUS2001) | none | LUS2001 has an empty message. | No program, since tests read no message. A test of the printer. Shown by `p/c/mismatch_msg.lus`. | own |
| Inductive types, A record's constructor with no name: where a name is needed it is "the constructor of `Point`"; LUS2024 lists the type's constructors | part | LUS2024 calls it "`.`" and lists nothing for a tuple type, a type variable or a stuck former. LUS2014 says "the constructor of the type". | No program, since tests read no message. Shown by `p/c/ctor_match_former.lus`, `p/i/nameless_message.lus`. | own |
| Inductive types: `type Name (params) { ... }` binds the label `Name` | none | The label is parsed and bound nowhere: LUS1004. | p2/type_label.lus | own |
| Inductive types, A `type` inside another value: one that nothing binds, as the type of a field, is a former over what it mentions; its label names it in its body; two written alike are one type | part | A `type` bound in a block is read. One that nothing binds is LUS9003, "does not read this form yet". | p2/unbound_type_shape.lus, p2/unbound_type_label.lus | own |
| Inductive types, The class of a `type`: a binder written `tracked` holds the fields by the table; inside a value held `tracked` a `ghost type` is read by its fields | part | A `linear type` held `tracked` works. `l: tracked List(Tok)` handed back as `(out = l)` is LUS4001. | p2/tracked_ghost_list.lus | 1.2 |
| Inductive types, Positivity: `Self` in an argument of a declared former follows its `#[polarity(...)]`; a binder it does not name is mixed, and `Self` there is refused | none | Every declared former is taken as positive in each `Type` argument. `Known::reads_a_property` names `Objective`, `Splits` and `Capturable`. | p2/positivity_undeclared.lus (LUS5004); p2/attribute_polarity.lus (accepted through a `strict` binder) | 1.2 |

## Count

Of 111 rules: 74 whole, 18 part, 19 none.

Some rules changed, moved in or are new, and are whole by a program run now:
- a running function declared to `Empty` never returns: `p2/whole/empty_never_returns.lus`;
- `_` in the place of a token is a request to the search: `token_hole.lus`;
- a token named for a `= _` binder is cast along a proof: `token_cast.lus`;
- a fact is answered by its type: `fact_by_type.lus`;
- no LUS2053 on a type of one value: `one_value_no_warning.lus`;
- two applications of one declared former are unified by their arguments: `declared_former_unify.lus`;
- `Self` under a `match` whose scrutinee holds a type of the cycle is LUS5004: `positivity_cycle_scrutinee.lus`;
- defaults are checked at the declaration: `tests/elaboration/call_errors.lus`;
- no top-level name holds a `linear` or `tracked` value: `p/x/declared_value_linear.lus`, `p/t/top_linear.lus`;
- a call may follow a call: `p/r/call_then_call.lus`.

One rule is whole by reading, not by a program: "an unknown of a program value is solved only by what holds where it stands". Each unknown holds the scope it was made in, and no stage decides it from another scope (`luminus_elaborator/CLAUDE.md`, `Own`). I found no program that tells the two apart.

**Moved out of this part.** Each belongs to the map of its new chapter:
- the kinds of a declared function, LUS4002, LUS4021 at the top level, a cycle as one block of levels, and the class of a `type` (`theory.md`). This includes the `Nest(T)` row, whose `match` passes the budget (`p/i/class_nest_ghost.lus`, LUS9002);
- LUS6006, LUS6002 and `Text`, C structs, and the value form (`compilation.md`);
- LUS2029, keys being closed, and `memory.static` (`values.md`);
- private constructors (`tokens.md`);
- one-value holes (`proofs.md`);
- a variable bound twice by a lambda's patterns, LUS1007 (`match`). The compiler accepts `function (x, x)` (`p/c/lambda_twice.lus`).

## Defects

Each is a program the compiler accepts and the text refuses, or one that gets LUS9003. These are fixed before anything else is built.

1. **A declared former is taken as positive in every argument.** `Bad = ghost type { Make(n: Neg(Self)) }` is accepted (`p2/positivity_undeclared.lus`), and with an intro and an elimination it proves `Empty` from no hypothesis (`p/r/positivity_declared.lus`).
2. **Entries at a counted callee are neither ordered nor named.** `Counted.(x, y)`, `Counted.(b, a)` (read today as `a = a, b = b`), the pattern `.(b, a) = c` at a type that runs, and `Counted.(b = y, a = x)` are all accepted, where the text says LUS2059 for the first three and LUS2058 for the last (`p2/bare_names_one_reading.lus`, lines 14, 15, 23, 16).
3. **A bad C symbol is accepted.** `"9abc"`, `"a-b"` and `""` pass where the text says LUS0001 (`p2/symbol_bad.lus`).
4. **Attributes with wrong arguments are accepted.** `#[inline(1)]`, `#[inline, noinline]`, `#[budget(0)]` and `#[budget]` pass where the text says LUS1015 (`p2/attribute_arguments.lus`).
5. **Misplaced attributes are accepted.** `#[inline]` before a `type`, a value or an `external`, and `#[budget]` before an `external`, pass where the text says LUS1015 (`p2/attribute_misplaced.lus`).
6. **LUS9003 on a variadic external.** `external printf: function (format: Pointer(Text), ..., value: u32) -> i32;` (`p2/variadic.lus`).
7. **LUS9003 on `.break` after an operand that is not a loop** (`p2/break_not_loop.lus`).
8. **LUS9003 on `self` in a parameter's default**, which should be LUS1004 (`p2/self_in_default.lus`).
9. **LUS9003 on a `type` written where nothing binds it**, as the type of a field, with or without a label (`p2/unbound_type_shape.lus`, `p2/unbound_type_label.lus`).
