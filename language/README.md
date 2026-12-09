# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
These files are the reference. `library/` holds the library and `examples/`
whole programs, all `.lus` files; the reference points to them instead of
repeating their code.

| File | What it states |
|---|---|
| [theory.md](theory.md) | Classes, marks, the rules, universes, conversion and equality: what the checker checks. |
| [syntax.md](syntax.md) | The grammar, definitions, application, inductive types, functions, `match`, blocks, termination, modules, tuple types. |
| [memory.md](memory.md) | Cells and paths: addresses, accesses, reads and writes. |
| [values.md](values.md) | Literals, operators, `loop`, constants and keys. |
| [proofs.md](proofs.md) | What a hole decides, and the judgments read off a type. |
| [tokens.md](tokens.md) | Private constructors, the search for tokens, traits and instances. |
| [concurrency.md](concurrency.md) | Invariants, waits and atomics: what the checker and the backend do with them. |
| [library.md](library.md) | The library, its roles, the target, `main`, the trace of an `Effects`, `alloca`. |
| [compilation.md](compilation.md) | What runs, and what a program observes of it. |
| [errors.md](errors.md) | What a run reports, and how an error is written. |

A code block marked `lus` is a whole file that checks, except that a line
whose comment says `error:` gets the code given there. Any other code block is
a piece of a file, where `..` or `...` stands for what is left out.

A **rule** is a section, or a paragraph or an item of a list that opens with
a bold lead-in ending in a period, as **Grounds.** below; the text of a
section before its first lead-in is a rule of its own, and so is the text
of a file under its title. It is named by its file,
the anchor of its section and the words of its lead-in, as anchors are
written: `syntax.md#match/a-match-on-an-address`. The programs of `tests/`
name the rules they are for (`tests/CLAUDE.md`). A section `References`
cites the sources a file rests on, and states no rule.

A name of the library in these files, as `Equal`, `Natural`, `Access` or
`Effects`, stands for the role it plays ([Roles](library.md#roles)): a rule
reads the declaration that plays the role, whatever a file binds that name
to.

**Grounds.** A rule refuses a program only for the soundness of what the
checker guarantees, for what is read to be what runs at no hidden cost, or
so that checking ends. Two spellings of one thing are both accepted, and
nothing is said of either. A warning says where what is written reads
otherwise than it means, and its fix writes what it means
([Warnings](errors.md#warnings)).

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

## What is trusted

The `external` declarations are the trust boundary: everything else is
checked. What a declaration states of a former it declares, its polarity and
its properties ([What a type is made of](theory.md#what-a-type-is-made-of)),
is part of its assumption. Each `external` of the library is paired with a
lemma proved in `model/`, and `model/README.md` lists the pairs and says where
a lemma states less than its `external`.

The checker is trusted too. Beyond the rules of [Core theory](theory.md), its
trusted parts are:

- the operations of the number systems computed in binary on closed values,
  a repeat of a closed count read by its count, and a `take`, a `drop` and a
  `length` of such a repeat at a closed count read by the counts
  ([Literals](values.md#literals)); the rules check each operation against
  the definition that plays its role ([Roles](library.md#roles));
- a declared function that reduces where its type names its value, as the
  externals of `fixed_integers.lus` and `floats.lus` on literals
  ([Constants and keys](values.md#constants-and-keys));
- the backend's table of instructions and of layouts
  ([Declared functions](compilation.md#declared-functions),
  [Layout](compilation.md#layout));
- the memory built into the checker: the cell of a local with its access and
  its frame mark `Frame(at)`, the address of a field, of a record or of a
  constructor of a variant, the cut of the access of a record or a variant
  by field and its mending with the shell, the start of a constructor in
  an empty cell, a cut whose shell keeps it and whose code stores the tag,
  the tag of a variant read through an access or a shell, and the address of a view of a cell of a
  some-type with its two moves, which the model owes or proves
  (`model/README.md`, The forms the checker has built in;
  [What is built in](memory.md#what-is-built-in),
  [A variant in a cell](memory.md#a-variant-in-a-cell),
  [Views](memory.md#views));
- `array_length`, which gives an erased array its length
  ([Arrays](memory.md#arrays));
- the two decided arithmetics and the checker of their certificates
  ([Decided arithmetic](proofs.md#decided-arithmetic));
- the walk that reads a judgment off a type, `depth`, `Splits`, `Objective`,
  `Capturable`, `NoSize`, `Plain` and `NoMask`
  ([What a type is made of](theory.md#what-a-type-is-made-of));
- of bytes: `layout` of the prelude, which the backend compares with its own,
  its law `layout_apart`, and `rep` ([Layout](memory.md#layout),
  [`Valid`](proofs.md#valid)); `low_byte` and `from_to_bytes` of `bytes.lus`
  and `address_as` of `memory.lus`, with their laws, and `bytes_from_numbers`, the law of the
  definition `from_numbers` ([`Valid`](proofs.md#valid));
  `held` and `held_bounded` ([Arrays](memory.md#arrays),
  [`Valid`](proofs.md#valid)); the order of bytes; what LLVM says of `load`,
  `store`, `memcpy` and `freeze`; IEEE-754.

A search that only proposes, of a certificate, a proof or a token, is not
trusted: what it proposes is checked. The **rules** of [Core theory](theory.md)
are written once, and the checker runs them over each definition as it writes
its terms; only what they accept stands. A block whose definitions the rules
accepted and that is then refused where it is admitted, for what it states of
its levels or of what it read, is a defect of the compiler (LUS7001).

## What is guaranteed

**Safety.** Nothing a program runs goes wrong: no read out of bounds or of a
cell not full, no overflow, no token lost or used twice, no cell ended twice,
no `Access` past its cell.

**Ending.** Code ends ([Termination](syntax.md#termination)): every recursion
and every loop goes down by a list or a measure, or each turn of a loop waits
on a signal, or the loop is a server loop whose every turn does an observable
event ([How it ends](values.md#loop)). Only an `unbounded` loop may run
forever, and a thread enters one only while it owes nothing.

**Waits.** A thread waits on another only on a signal ranked below all it
owes ([Waits](concurrency.md#waits)). Under these assumptions, every wait
outside `unbounded` code returns, and no two threads wait on each other:

- the scheduler is weakly fair: a thread that can step steps;
- every store becomes visible to every thread. This is an `external` of a
  module of the library, as `classical.lus` is: a lock over weak memory orders
  imports it, and a lock over `.Sequential` cells imports nothing;
- LLVM keeps the reads of a loop that spins, and `pthread_join` returns once
  the thread has ended;
- a kernel wait returns once its signal is set, as the lemma of each blocking
  `external` says;
- the outside world answers a request on which a thread waits, which no
  program controls: a thread waits so only while it owes nothing.

So every thread ends, calls `exit`, runs `unbounded` code while it owes
nothing, waits on the outside world while it owes nothing, or does
observable events without end in a server loop. `model/` proves the rule
over a system of threads, signals and ranks (`no_fair_infinite_run` of
`waits/termination.v`): no fair run of it is infinite. Two steps are not
proved: that a program of the machine is a run of that system, and that every
loop the checker accepts has such ranks, its cycle's place, then its
measure, then its place in the body.
