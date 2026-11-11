# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
These files are the reference. `library/` holds the library and `examples/`
whole programs, all `.lus` files; the reference points to them instead of
repeating their code.

| File | What it states |
|---|---|
| [theory.md](theory.md) | Classes, marks, the rules, universes, conversion and equality: what the kernel checks. |
| [syntax.md](syntax.md) | The grammar, definitions, application, inductive types, functions, `match`, blocks, termination, modules, tuple types. |
| [memory.md](memory.md) | Cells and paths: addresses, accesses, reads and writes. |
| [values.md](values.md) | Literals, operators, `loop`, constants and keys. |
| [proofs.md](proofs.md) | What a hole decides. |
| [tokens.md](tokens.md) | Private constructors, the search for tokens, traits and instances. |
| [concurrency.md](concurrency.md) | What the checker and the backend do with invariants and atomics. |
| [library.md](library.md) | The library, the target, `main`, the trace of an `Effects`, `alloca`. |
| [compilation.md](compilation.md) | What runs, and what a program observes of it. |
| [errors.md](errors.md) | What a run reports, and how an error is written. |

A code block marked `lus` is a whole file that checks, except that a line
whose comment says `error:` gets the code given there. Any other code block is
a piece of a file, where `..` or `...` stands for what is left out.

**Grounds.** A rule refuses a program only for the soundness of what the
checker guarantees, for what is read to be what runs at no hidden cost, or
so that checking ends. Two spellings of one thing are both accepted, and
nothing is said of either. A warning says where what is written reads
otherwise than it means, and its fix writes what it means
([Errors](errors.md)).

## Principle

Two layers, and only the first is the language:

- **Core**: what the checker knows. Quantitative type theory with the classes
  of [Classes](theory.md#classes), inductive types, `match`, blocks and
  definitions. At runtime it means only "call a function" and "build or take
  apart an inductive value".
- **Assumed**: everything that touches the machine (memory, effects, threads,
  fixed integers) enters as `external name: T;`, a name with a type and no body
  ([Definitions](syntax.md#definitions)). Memory is a library: an address is a
  value, a `Pointer(T)`, and the right to use it is a token, an `Access` or an
  `Allocation`, which the checker counts and the program does not run
  ([Cells and paths](memory.md) and
  [The search for tokens](tokens.md#the-search-for-tokens)).

The `external` declarations are the trust boundary: everything else is
checked. Each `external` of memory and of concurrency in the library is a
lemma proved in `model/`, and `model/README.md` lists the pairs and says where
a lemma states less than its `external`.

The checker is trusted too. Beyond the rules of [Core theory](theory.md), its
trusted parts are:

- closed `Natural` values computed in binary, and a repeat of a closed count
  read by its count ([Literals](values.md#literals));
- the equations of the externals of `fixed_integers.lus` on literals
  ([Constants and keys](values.md#constants-and-keys));
- the backend's table of instructions ([Compilation](compilation.md));
- the cell of a local with its access and its frame mark `Frame(at)`, the
  address of a field, and the cut of the access of a record by field and its
  mending with the shell ([Cells and paths](memory.md));
- the two decided arithmetics and the checker of their certificates
  ([Decided arithmetic](proofs.md#decided-arithmetic));
- the judgments `depth`, `Splits`, `Objective` and `NoMask`
  ([Depth](proofs.md#depth), [`Splits`](proofs.md#splits),
  [`Objective`](proofs.md#objective), [Invariants](concurrency.md#invariants));
- of bytes: `layout` of the prelude, which the backend compares with its own,
  its law `layout_apart`, and `rep` ([Cells and paths](memory.md),
  [`Valid`](proofs.md#valid), [Compilation](compilation.md)); `low_byte`,
  `from_numbers`, `address_as` and `from_to_bytes` of `bytes.lus` with their
  laws ([`Valid`](proofs.md#valid)); `held` and `held_bounded`
  ([Cells and paths](memory.md),
  [Decided arithmetic](proofs.md#decided-arithmetic),
  [`Valid`](proofs.md#valid)); the order of bytes; what LLVM says of `load`,
  `store`, `memcpy` and `freeze`; IEEE-754.

A search that only proposes, of a certificate, a proof or a token, is not
trusted: what it proposes is checked. The **kernel** checks again, by the rules
of [Core theory](theory.md), each definition the checker accepted, in the terms
the checker wrote; only what it accepts stands. A definition it refuses is a
defect of the compiler (LUS7001).

**Safety only.** The checker proves that nothing a program runs goes wrong: no
read out of bounds, no overflow, no token lost or used twice. It proves no
liveness: not that an `unbounded` loop ends
([Termination](syntax.md#termination)), that a wait comes back, or that no two
threads wait on each other. A wait on another agent asks the thread's
`Blocking` of `effects.lus`, so a signature says where a program may wait
forever.
