# Audit 7, second pass: the rules of theory.md, compilation.md, errors.md

Each rule of `map.md` was judged. Below is every one that is not `keep`.
"Sure" is how sure I am of the verdict: high, medium or low. Programs
cited are under `p/`.

## Rules that are not keep

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| theory.md, Where marks are written: "A binder whose type is `Unit` at the instance is left out of the call, and a result field of type `Unit` is not given" | special case | State it of any type of one value (**Eta**: a type of one constructor with no field, a tuple type of none, and records of such). syntax.md's "a hole of type `Unit` is `.()`" (Application, Holes) becomes the same rule | The checker builds the one value whatever its name. The compiler already leaves out a binder of `One = type { Only }`, generic or not (p/one_value_left_out.lus passes). The text refuses what the compiler accepts | high |
| theory.md, Three kinds, *is tracked*: "the fields of its result ... are held as the fields of a value held `tracked`: a `free` one at `ghost`" | unclear | Say which wins in a tracked function: the field held at `ghost`, which the first sentence asks. The general sentence would then say "a field the result holds in the program" | It contradicts the same section: "The fields of the tuple a body ends in stand where the result stands ... So a field in the program counts 1 there, whatever its class". The compiler took the second reading (p/kinds2.lus L7, LUS4001) | high that it reads two ways |
| theory.md, Where marks are written: "A definition or a binding that may not end runs, whatever its result ... Written `ghost function`, what may not end in it stands in an erased position, which is LUS5003" | duplicate | Keep it in syntax.md, Termination, **May not end**, which says the same with more ("A binding whose value may not end runs where it is written, whatever its class"). theory.md points there | Two texts of one rule | high |
| theory.md, Where marks are written: "An erased function is mentioned in erased positions only (LUS4002)" | duplicate | Keep it here, adding "or tracked" from syntax.md (Definitions: "An erased or a tracked function has no address: used as a value where it runs, it is LUS4002"). syntax.md points here | One code, two texts that already differ: syntax.md names tracked functions, theory.md does not | high |
| theory.md, Rules, rule 2: a declared type writes its class; a `type` or tuple type has the class of its fields; a function type is `free` or `ghost` | duplicate | One home: rule 2, the list of the class of every type. Move into it the two clauses only syntax.md states: "used once and needs a tag ... is in the program", and the recursive and `Nest(T)` cases. syntax.md, Inductive types ("The class of a `type`"), Functions ("The class of a function type") and Definitions ("Declared types") then point to it | Today rule 2 relies on the tag clause only through its example `Option(Access(at, value))` "since ... its constructors need a tag". The clause itself is stated only in syntax.md | high |
| theory.md, Rules, rule 3: "Generic code is monomorphized" | duplicate | Keep it in compilation.md, Instances. values.md, Constants and keys ("The definition is compiled once per value of its keys and its `Type` binders") points there too | Three texts of one rule | high |
| theory.md, Rules, rule 4: "`NaturalLessOrEqual` is defined by recursion on its two numbers ... `NaturalLess(m, n)` is `NaturalLessOrEqual(.Successor(m), n)`" | duplicate | Keep it in `library/prelude.lus`. Its comment can say that a lemma names its numbers | A definition of the library restated. The rule it supports, that a proof of `Unit` says nothing, follows from rule 4 already | high |
| theory.md, Conversion, **Quotients**: the declaration of `Quotient` and the constructors of `Equivalent` | duplicate | Keep the declaration in the prelude. Keep here what the kernel does: no tag, no eta, no index unification on `.Class`, only `match` reads it | The prelude is the declaration | medium |
| theory.md, Rules, rule 5: "a type all of whose constructors but one are never built has that one value" | unclear | Say whether a `match` that runs on a *ghost* value of such a type is allowed. If yes, the general rule is "where at most one constructor fits **or can be built**" | Reading A: of values in the program only, next to "A value in the program whose type has no tag ...". Reading B: of every value, since the sentence follows rule 5's count "at most one constructor fits". The compiler takes A (p/rule_five.lus `of_res`, LUS4003). B is sound, since nothing tells the constructors apart. Agda and Rocq treat a branch on an empty field as absurd, never as a test | medium |
| theory.md, Rules, rule 5: "A `match` on an address reads the tag in the cell, and takes its erased content apart whatever its constructors" | duplicate | Keep it in syntax.md, `match`, "A `match` on an address" | Stated there in full | high |
| theory.md, Rules, rule 6: "A call of a tracked function is no term" | duplicate | Remove. Rule 6 already says "A call is a term only when its callee is no tracked function" | The same rule twice in one rule | high |
| theory.md, Rules, rule 6: "The checker infers this, over a whole cycle of forward declarations at once" | how, not what | Say what is accepted: "the actions are the least set that these rules allow". "At once" is how it is found | Observable: the least set decides which calls in a cycle are terms (tests/actions/definitions.lus). The order of inference is not | medium |
| theory.md, Universes: "the content `P` of `Invariant` is at it" | duplicate | Keep it in concurrency.md, Invariants, which states it with its code. theory.md defines the lowest level and names no former | Two texts | high |
| theory.md, Conversion, **Arithmetic**: "`+`, the `-` of `Integer`, `signed_difference`, `integer_negation` and a `*` by a closed number are read as such, and `natural_difference(a, b, p)` is exactly `a - b`" | by name | The library states which of its functions the arithmetic reads, as a block already states `Known::Interpreted` (architecture.md, Decided holes). The rule says "the functions the library states as sum, difference, negation and product by a number" | The names are the library's. The compiler already reads them through a statement, so the text can too | low: settle by whether those statements are a form a library file writes, or only something the compiler knows |
| theory.md, Conversion, **Rules of computation**: "a definition is above ... every one of a module that stands before its own in the order of a run ([Errors](errors.md))" | how, not what | Say "every definition of a module its own reaches" | `rhs` can only name what its module reaches, and such a module is always of a lower height. So the tie-break by path in the order of a run never decides a comparison, and no program observes it | high |
| theory.md, Conversion, **A bound** | duplicate | Keep it in errors.md, Limits ("No answer depends on a budget"). theory.md points | Same rule | high |
| compilation.md, intro: "A function whose result is `constant` runs in the checker, and what runs receives its value" | duplicate | Keep it in values.md, Constants and keys | Stated there | high |
| compilation.md, Layout: "`Text` has no size of its own, and neither has any other declared type of class `free` or `linear`" | duplicate | Keep it here. syntax.md, Definitions ("Declared types": "one the table does not hold has none, as `Text`: a binder of it in the program is LUS6002") points here | Same rule, two texts | high |
| compilation.md, Layout, niche of a scalar: the four forms `NaturalLess(natural(f), c)`, `NaturalLessOrEqual(natural(f), c)`, `NaturalLess(c, natural(f))`, `NaturalLessOrEqual(c, natural(f))`, `c` a numeral | special case | The niche of an unsigned field is the interval that its constructor's `ghost` fields imply, as decided arithmetic reads them. That accepts `f != 0`, `f == c`, two bounds in one field, and a bound through a definition the arithmetic reads | Rust gets niches from declared ranges (`NonZero*`, and the pattern types under design, `u32 is 1..`), by what the type states and not by a list of forms. Here the reader of facts exists already. The size is observable (`size`, C structs), so a narrower rule makes values larger for good | medium: settle by whether the interval of an arbitrary reading is cheap and deterministic enough for layout |
| compilation.md, Layout: "A tuple takes no niche from its proofs" | special case | A tuple takes the niche of its fields as a record does | Rust lays out `Option<(NonZeroU8, u8)>` in 2 bytes: a tuple takes its fields' niches. A tuple and a `type` of one constructor have the same layout here, so the niche can follow. Today `Option((value: u8, below: value < 200))` is 2 bytes and the named form 1 (tests/memory/layouts.lus `loose`) | medium: I found no stated reason; settle by whether the C struct of a tuple must not change, which a niche does not change |
| compilation.md, LUS6002: "Such a type is refused wherever the build lays it out, behind a `Pointer` too" | unclear | Say that `Pointer(T)` is one word whatever `T` is, and that only a read, a write or a call that needs `size(T)` lays `T` out | Reading A: a `Pointer(Text)` binder is LUS6002, since `Text` has no layout. That contradicts Declared functions ("a `Pointer(Text)` `char *`") and Layout ("`Pointer(T)` ... one word ... whatever their types name"). Reading B: only what reads through the pointer | high that it reads two ways |
| compilation.md, Instances: "Every `Type` binder, every key ... is monomorphized ... compiled once per instance" | duplicate | Keep it here. values.md, Constants and keys ("compiled once per value of its keys and its `Type` binders"; "keys without the word") points here, keeping its rules of what is chosen at compile time | Two texts | medium: either place serves |
| compilation.md, Instances: "Every instance is reached from `main` in finitely many steps (LUS6004)" | duplicate | Keep it in values.md, Constants and keys, which states the rule and its code twice | Three texts | high |
| compilation.md, Control: "A recursive call anywhere else ... is LUS5002 in a `loop`" | duplicate | Keep it in values.md, `loop`. syntax.md:797 repeats it too | Three texts | high |
| compilation.md, Control: "A `loop` is compiled in place ... The code after a `match`, block or loop that a call of a loop jumps out of is a label" | duplicate | Keep the translation in values.md, `loop` (The translation). Keep here only the guarantee: no stack grows and no function is made | Two texts | medium |
| compilation.md, Values: "`alloca` is a variable-length array, whose cell ends at the `}` of its block, and in a loop at the end of each turn" | duplicate | Keep it in library.md, The stack | Stated there with its codes | high |
| compilation.md, Values: "One block is copied into another only where one of the two is written while the other is still read"; "more than 4096 leaves ... held in memory and passed by their address ... as C's `sret`" | how, not what | Move to the backend's documentation. Keep here only what C sees, which Declared functions states | No program observes either except by speed. The C prototype is fixed by the layout, not by 4096 | medium |
| compilation.md, Values: "A function value is a code address. A lambda is a closed top-level function, with no captures and nothing allocated" | duplicate | Keep it in syntax.md, Functions ("so a lambda is a code address and nothing of the program stands behind a function value") | Two texts | high |
| compilation.md, Values: "a call of a field of an instance given as a key is a direct call" | duplicate | Keep it in values.md, Constants and keys ("every call through it is direct") | Two texts | high |
| compilation.md, Values: "A mention of a top-level definition that is not a function is its value form, never a call" | duplicate | Keep it in syntax.md, Definitions, which says it and points here | Two texts | high |
| compilation.md, **Atomics**: "on Arm, POWER and RISC-V a branch on the value read follows it"; "On arm64 an instruction that writes a sequential cell is followed by `dmb ish`, and one that reads it is preceded by `dmb ishld`" | how, not what | Keep the guarantee, "a read whose order does not acquire never passes a later store", and the C11 order of each instruction. Move the instruction sequences to the backend | The guarantee is observable: it rules out load buffering. The fences are one way to give it, and the C11-to-hardware mappings (Sewell's tables) are a choice of the backend | high |
| compilation.md, Declared functions: "a code address (LUS6011) ... do[es] not cross by value" | no gain | Let a function value whose type has a C prototype cross: give it the C convention where it is made or taken, as Rust types `extern "C" fn` and Zig `callconv(.C)` | It refuses `qsort` with a comparator, `pthread_create` (which `spawn` itself calls), `atexit` and `bsearch`. Someone writing to the C library writes these. Soundness is not at stake: the C side is trusted at an `external` already, and Symbols already gives a `public` definition a C prototype | medium: settle by whether a function value may carry a convention in its type at no cost to the other function values |
| compilation.md, the LLVM attributes and `--no-attributes` | how, not what | Move to the backend's documentation | The text says it: "None changes what a program means". No program observes it | high |
| compilation.md, Declared functions: "one symbol has one C type (LUS6006)" | duplicate | Keep it here. syntax.md, Definitions points | Two texts | high |
| errors.md, Limits: the list of where LUS9002 is said ("a hole or a search that passes a budget of [`loop`], [Decided arithmetic], ...") | duplicate | Say once: "a budget passed anywhere is LUS9002" | Each section already names LUS9002 (proofs.md five times, tokens.md, values.md), and the list must follow each new budget | medium |
| errors.md, Limits: "The moves, the builds and the splits of the search, and the equations of constructors ... spend the work of the definition" | how, not what | Move to the compiler. The language says only that every budget is finite and is a setting of the run | Observable only in where LUS9002 falls at a given setting, which no answer may depend on | high |

## What is missing

- **theory.md, rule 2: a field marked `tracked` over a `ghost type`.** Say
  what class a field marked so gives a record. It should give the class
  the binder gives: used once where the ghost type's fields, as applied,
  may be. Today rule 2 does not say. syntax.md says only that "inside a
  value held `tracked` a `ghost type` is read by its fields". The
  compiler makes such a record `ghost` and loses the token
  (p/tracked_tuple_class.lus).
- **theory.md, rule 2: the tag clause.** A `type` used once whose
  constructors need a tag is in the program. It is in syntax.md and in
  an example only (the merge above).
- **compilation.md: the convention of a function value that C calls.**
  Symbols gives a `public` definition a C prototype. Nothing says what a
  code address C receives may be. This is needed if LUS6011 goes.
- **errors.md: the exit status of a wrong use of the command line.** The
  compiler exits 2 and says so in its usage text. The spec states only
  zero and not zero.

## Counts

Of the 140 rules of `map.md`, 104 are **keep**. The other 36: 22
duplicate, 3 special case, 1 no gain, 6 how, not what, 1 by name, 3
unclear. Some of these 36 are one sentence of a rule whose other
sentences are kept.

## Proposals, those that remove or merge the most first

1. **compilation.md keeps only what is its own.** Drop the 11 sentences
   held elsewhere: monomorphization, LUS6004, LUS5002, the loop's
   translation, `alloca`, the lambda, the direct call of a key, the value
   form, `constant`, LUS6006 and `Text`. Keep layout, the C crossing and
   the cost guarantees.
2. **One home for the class of a type, in theory.md rule 2.** It takes
   in syntax.md's tag clause, recursive case and `Nest(T)`. It adds the
   missing clause for a field marked `tracked` over a `ghost type`.
   Three passages of syntax.md become pointers.
3. **theory.md stops restating six rules.** These are:
   - may-not-end and LUS5003 (syntax.md);
   - the `match` on an address (syntax.md);
   - the lowest level of `Invariant` (concurrency.md);
   - the bound (errors.md);
   - monomorphization (compilation.md);
   - the definition of `NaturalLessOrEqual` and the declaration of
     `Quotient` (prelude).

   Rule 6 also drops its second "a call of a tracked function is no
   term".
4. **Implementation detail moves to the compiler's documentation.** This
   is the arm64 fences and the branch after a load, the 4096 leaves,
   `sret` and block copies, the LLVM attributes, how a search spends a
   budget, and the path order of a run as a precedence. None is
   observable.
5. **Three unclear rules get one reading each.** These are the result
   fields of a tracked function, a constructor never built (rule 5), and
   LUS6002 "behind a `Pointer` too". The first explains a gap of
   `map.md`.
6. **"`Unit` left out" becomes "a type of one value left out".** It
   then covers the hole of type `Unit` too. The compiler already does
   this.
7. **Wider niches.** Read an unsigned field's niche from any bound its
   proofs decide, and let tuples take niches as records do.
8. **Let code addresses cross to C** with the C convention in the
   function type, in place of LUS6011.
9. **errors.md says LUS9002 once**, in place of listing the sections
   that say it.
