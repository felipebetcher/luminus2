# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
This file is the reference. `library/` holds the library and `examples/`
whole programs, all `.lus` files; the reference points to them instead of
repeating their code.

A code block marked `lus` is a whole file that checks, except that a line
whose comment says `error:` gets the code given there. Any other code block is
a piece of a file, where `..` or `...` stands for what is left out.

## 0. Principle

Two layers, and only the first is the language:

- **Core**: what the checker knows. Quantitative type theory with the classes
  of section 1.1, inductive types, `match`, blocks and definitions. At runtime
  it means only "call a function" and "build or take apart an inductive
  value".
- **Assumed**: everything that touches the machine (memory, effects, threads,
  fixed integers) enters as `external name: T;`, a name with a type and no
  body (section 2.2). Memory is a library: an address is a value, a
  `Pointer(T)`, and the right to use it is a token, an `Access` or an
  `Allocation`, which the checker counts and the program does not run
  (sections 2.10 and 4.6).

The `external` declarations are the trust boundary: everything else is
checked. Each `external` of memory and of concurrency in the library is a
lemma proved in `model/`, and `model/README.md` lists the pairs and says where
a lemma states less than its `external`.

The checker is trusted too. Beyond the rules of section 1, its trusted parts
are:

- closed `Natural` values computed in binary, and a repeat of a closed count
  read by its count (2.11);
- the equations of the externals of `fixed_integers.lus` on literals (2.15);
- the backend's table of instructions (5);
- the cell of a local with its access and its frame mark `Frame(at)`, the
  address of a field, and the cut of the access of a record by field and its
  mending with the shell (2.10);
- the two decided arithmetics and the checker of their certificates (3.1);
- the judgments `depth`, `Splits`, `Objective` and `NoMask` (3.6, 3.7, 3.8,
  4.8);
- of bytes: `layout` of the prelude, which the backend compares with its own,
  its law `layout_apart`, and `rep` (2.10, 3.5, 5); `low_byte`,
  `from_numbers`, `address_as` and `from_to_bytes` of `bytes.lus` with their
  laws (3.5); `held` and `held_bounded` (2.10, 3.1, 3.5); the order of bytes;
  what LLVM says of `load`, `store`, `memcpy` and `freeze`; IEEE-754.

A search that only proposes, of a certificate, a proof or a token, is not
trusted: what it proposes is checked. The **kernel** checks again, by the
rules of section 1, each definition the checker accepted, in the terms the
checker wrote; only what it accepts stands. A definition it refuses is a
defect of the compiler (LUS7001).

**Safety only.** The checker proves that nothing a program runs goes wrong:
no read out of bounds, no overflow, no token lost or used twice. It proves no
liveness: not that an `unbounded` loop ends (2.8), that a wait comes back, or
that no two threads wait on each other. A wait on another agent asks the
thread's `Blocking` (4.2), so a signature says where a program may wait
forever.

## 1. Core theory

### 1.1 Classes

Every type has a class, which answers two questions: is a value of it **in
the program**, with bytes or code at runtime, and is it **used once**,
counted with a count that must be 1?

| Class | In the program | Used once |
|---|---|---|
| `free` | yes | no: copied, used any number of times |
| `linear` | yes | yes |
| `tracked` | no | yes |
| `ghost` | no | no |
| `proposition` | no | no, and two values of one type are one value |

A value of a `tracked` type is a **token**. What is `ghost` is **erased**. A
type of class `proposition` is a **proposition** and its value a **proof**,
held and counted as a `ghost` value is (1.5).

The class comes from the type (rule 2 of 1.3): `u64` and `Pointer(u64)` are
`free`, an `ArrayList` and a `Thread(R)` `linear`, `Access` and `Heap`
`tracked`, `Natural` and every proof `ghost`. A variable is **held** at the
class of its type wherever it is bound, unless a mark on its binder says
otherwise (1.2). So a signature says what exists at runtime:
`function (T: free Type, vector: Pointer(ArrayList(T = T)), held: ghost
ArrayList(T = T), read: Access(vector, held, part = _), index: u64)` takes `vector` and `index`
at runtime, and one token, `read`.

**Counting.** The checker counts the uses of each variable in a body. A use
stands in a position that:

- **runs**: an argument for a binder held `free` or `linear`, or a field or a
  scrutinee in the program of a value in the program;
- **is tracked**: an argument for a binder held `tracked`, or a field or a
  scrutinee held so. A `linear` value given there is used, once;
- **is erased**: inside a type, an argument for a binder held `ghost`, the
  value of a binding written `ghost`, the body of an erased function (1.2),
  or a lambda where an erased value is expected (2.5). Every binder a term
  there brings is held `ghost`. The body of a lambda for a tracked function
  type is tracked wherever the lambda stands.

A use counts 0 where it is erased and 1 elsewhere, and a variable that flows
into a binder held `free` counts `*`, many (2.7). The result of a function,
and each field of the tuple written as its result, is a use that counts 1
(1.2). Counts add across the body (`0 + x` is `x`, any other sum `*`) and
multiply by the position (`0 x` is 0, `1 x` is `x`, `* *` is `*`). A
variable held `free` allows any count, one held `linear` or `tracked` exactly
1, one held `ghost` 0. Anything else, not used, used twice or used by one
branch and not another, is LUS4001: "usage of `vector` does not match its
type, which is used once". A record is counted field by field (2.10), so the
error may name a path, `vector.buffer`.

**Known by the checker** is another axis than the class. `ghost` is not
compile-time evaluation: an erased value may depend on the input, as the
`items` of an `ArrayList` do. What the checker knows is a constant,
`constant e`, or a key, `name: constant T`, which has the class of its type,
is known in the body and is erased at the call (2.15).

### 1.2 Where marks are written

A mark, `free`, `linear`, `ghost` or `tracked`, is a prefix of a type that
names a class. Nothing infers one. Before the type of a binder it says how
the binder holds the value:

- `ghost`: the binder only mentions the value, which is neither in the
  program nor counted. On a `ghost type` whose fields, as applied, may hold a
  token (`List(Entry)`, or `List(T)` with `T: Type`), it says that the binder
  holds no token, in a value held `tracked` too (2.4).
- `tracked`: the binder owns the value out of the program, counted and with
  no bytes. It stands on a `linear` type, on a `ghost type` whose fields may
  be used once (`nodes: tracked List(Entry)`), and on a type whose class is
  not known.
- `linear`: the binder uses a copyable value once. On a type whose class is
  not known, `x: linear T`, the type must be `free` or `linear` at each
  instance, or the call is LUS2019.

On a type whose class is not known, a mark is read at each instance, and the
generic body counts the type as `linear` (rule 2 of 1.3). At an instance of
class `ghost` the binder holds a fact and nothing is counted: `held: tracked
match Writes(order) { .Yes { Q } .No { Unit } }` owns a `Q` or holds a
`Unit` (4.10). At an instance of class `free`, `tracked` holds the value at
`ghost`. A binder whose type is `Unit` at the instance is left out of the
call, and a result field of type `Unit` is not given: the checker builds the
value (2.3).

A mark that changes nothing has no effect: `tracked Heap`, `free u64`, `ghost
Natural`, `linear` on a `linear` type or on one of a class not known that is
known to be used once, `ghost` on `constant T`.
`tracked` on a `free` type means `ghost`. A mark the type cannot have is
LUS2018: `free` on a type not known to be `free`, and `linear` on a type of
class `tracked` or `ghost`. A mark stands at the head of the type of a binder
or of a field of a result tuple. Inside a larger type, or at the head of a
result, it is LUS2018: `ghost function` and `tracked function` say the
latter.

The fields of the tuple a body ends in stand where the result stands, and
what the result holds is the caller's (4.4). So a field in the program
counts 1 there, whatever its class: `function (v: linear u64) -> (out: u64)
{ (out = v) }` uses `v` once. Any other value built in the body holds its
fields at their classes, inside the result too: `-> Option(u64) {
.Some(value = v) }` copies `v` into a `free` field, which is LUS4001.

A mark before `Type` selects a set of types (rule 2 of 1.3), before `type`
states its class (2.4), and before `function` states its kind (below).
`proposition` stands before `Type` and `type` only. On a binder it is
LUS2018: a binder holds a proof as the class of its type says.

**Three kinds of function.** A binder is **declared** of the class its type
and its mark give. A function:

- **is erased** when it is written `ghost function`, when its result is a
  type (a type former, 2.5), or when its result is of class `ghost` and no
  binder is declared of a type known to be used once (rule 2 of 1.3). A
  binder of a class not known, `a: T` with `T: Type`, does not make it run:
  `symmetry` of the prelude is erased. An erased function counts nothing:
  every binder is held `ghost`.
- **is tracked** when it is written `tracked function`. It emits no code and
  counts its tokens. Its binders, the fields of its result and every binder
  of its body are held as the fields of a value held `tracked` (2.4): a
  `free` one at `ghost`, a `linear` or `tracked` one `tracked`. Nothing in
  its body runs (rule 6 of 1.3), it admits any `match` (rule 5), and it ends
  (2.8).
- **runs** otherwise. A function whose result is of a class not known, a
  bare `T` with `T: Type`, runs: `ghost function` erases it, as it does
  `nth`.

A definition or a binding that may not end runs, whatever its result (2.8).
Written `ghost function`, what may not end in it stands in an erased
position, which is LUS5003. An erased function is mentioned in erased
positions only (LUS4002).

### 1.3 Rules

1. **Types only see the erased fragment.** Every occurrence inside a type
   counts 0, so a value used once may appear in a type after its use:
   `ArrayList(with_last(items, item))` mentions a moved `item`. There a mark
   on a variable's type is not looked at, and building a value counts its
   arguments 0. A mark is looked at where a value must exist: `item < x`
   with `item: ghost u64` is an error at `item`. In an erased position a
   local is its value, and a local with an address is the content of its
   cell (2.10).
2. **Every type has a class**, a property of the type and not of a binder:
   - a declared type or former writes its class in the place of `Type`
     (2.2);
   - a `type` or a tuple type has the class its fields give, unless a mark
     before `type` states it (2.4, 2.13);
   - a function type is `free` when the function runs, and `ghost` when it
     is erased or tracked (2.5);
   - `Type` is `ghost`;
   - a type variable has the class its sort says: `T: free Type` is `free`
     and `T: ghost Type` `ghost`; `T: linear Type` counts as `linear`, `T:
     tracked Type` as `tracked`, and `T: Type` as `linear`;
   - an application whose head is a variable or a projection that does not
     reduce, and a call of a definition that does not reduce, have the class
     of the sort that ends the declared type of the head, as a variable
     does: `less(a, b)` with `less: function (a: T, b: T) -> ghost Type` is
     `ghost`. A projection that does not reduce, to a field whose type is a
     marked sort, has the class of that sort;
   - a `match` that does not reduce has the class its branches share, a
     branch that is the same `match` again not counting, and counts as
     `linear` where they differ;
   - anything else not known counts as `linear`.

   A class is **known** when these rules give it whatever the type variables
   stand for: `Pointer(T)` is `free`. "Counts as" is the class a generic body
   is checked at; an instance may have another. A type is **known to be used
   once** when its class is known to be `linear` or `tracked`, or a field is
   of such a type, as `(a: T, access: Access(at, value))` is; it counts as
   `linear`. A type that counts as `tracked` is read as known to be used once
   wherever a binder or a result decides an action or a kind of function
   (rule 6, 1.2). The classes of `Pointer(T)` and `Array(T, n)` are in 2.10,
   those of the tokens of the library in 4.2 and 4.6.

   The class of an applied type is computed after substitution:
   `Option(u64)` is `free`, `Option(Thread(R))` `linear`,
   `Option(NaturalLess(a, b))` `ghost`, and `Option(Access(at, value))`
   `linear`, since it is used once and its constructors need a tag. There
   are no class variables.

   A mark on `Type` selects types: `free Type` the `free` ones, `linear Type`
   those in the program, `tracked Type` those not in the program, `ghost
   Type` the `ghost` ones, `proposition Type` the propositions, which belong
   to `ghost Type` and `tracked Type` too, and `Type` all. An argument for a
   binder of a marked sort must have a class the sort holds, checked at each
   call (LUS2019). Where a sort is expected, a `match` is checked branch by
   branch against it (LUS2019).
3. **Types are erased.** There are no type descriptors at runtime and no
   `match` on a `Type`. Generic code is monomorphized (5).
4. **Proofs are values of propositions.** A proposition is a `proposition
   type`, a call of a former declared `-> proposition Type`, `Equal`, a
   function type to a proposition, or a tuple of propositions. A proof,
   always erased, is a **fact**; so is a `ghost` value of a type that states
   something without being a proposition, as an `Accessible` (2.14).

   Which constructor proved a proposition is no data. A `match` on a proof
   of a proposition of several constructors gives a proof, or refutes with
   no branch. A proposition of at most one constructor, whose fields are
   propositions or values its result indices fix, none naming the
   proposition, is taken apart wherever any value is expected, as Lean and
   Rocq eliminate a singleton: `Empty` refutes, and a `match` on `Equal`
   gives data (the cast of 1.5). One with a field that is no proposition is
   taken apart only where a proof is expected. A field of a proof is read
   only where its type is a proposition. Data taken out of a proof is
   LUS2045.

   `NaturalLessOrEqual` is defined by recursion on its two numbers, with no
   index: `Unit` from `.Zero`, `Empty` from a successor to `.Zero`, and the
   predecessors from two successors. `NaturalLess(m, n)` is
   `NaturalLessOrEqual(.Successor(m), n)`. A lemma about it names its
   numbers, since a proof of `Unit` says nothing of them.

   **What a proposition holds.** A proposition is objective by its sort
   (3.8). So each field of each constructor of a `proposition type` is a
   proposition; or a value its result indices fix, as a variable or under
   constructors only, as `k` in `Self(from, .Successor(k))` of `Reach`; or a
   value of an objective type (3.8). A field `value: T` with `T` a parameter
   is objective where the former has a parameter `objective: Objective(T) =
   _`, decided at the `T` of each use. Any other field is LUS2047: taken
   apart twice, `Squash(Access(at, value))` would give the token twice. No
   fact of a thread is a proposition (4.10). An `external` declared `->
   proposition Type` promises that its propositions are objective.
5. **Matching with nothing to look at.** In an erased position and in a
   tracked function, any `match` is allowed. In a function that runs, a
   `match` on a value not in the program, erased or held `tracked`, is
   allowed only where at most one constructor fits its type (2.6); otherwise
   it is LUS4003. With none it is a refutation with no branch. With one it
   binds the fields and compiles to its branch; it is no use of an erased
   value, and the one use of a value held `tracked`. A type of several
   constructors is so taken apart where its indices leave one, after a test
   that runs has told which, as in `pop` of `chain.lus`. A value in the
   program whose type has no tag (3.3, 5) is taken apart the same way, and a
   type all of whose constructors but one are never built has that one value
   (5). Any other `match` on a value in the program is a jump on its tag and
   a use of it. A `match` on an address reads the tag in the cell, and takes
   its erased content apart whatever its constructors (2.6).
6. **An action is not a term.** A function type **takes or gives a value
   used once** when the function runs or is tracked and a binder or the
   result is declared of a type known to be used once, or a binder is
   written `tracked`. A definition is an **action** when its type is such a
   type, or when its body, where it runs, mentions an action or binds a
   local with an address (2.10). A call through a function value of such a
   type, a parameter or a field of a key, mentions an action, and so does
   handing an action on: `twice(f = boxed, n = a)`. A mention in an erased
   position, or the name of a definition given as a field of a constructor
   or a tuple, runs nothing. A call under `constant`, or of a function the
   checker runs, stands for the value form the checker computes (2.15). A
   binder or a result of a type not known to be used once makes no action,
   so `absurd` and `cast` stand in types. The checker infers this, over a
   whole cycle of forward declarations at once. A declared function is an
   action by its type alone.

   A call is a **term** only when its callee is no tracked function and no
   action, the type of its callee, whatever its head, neither takes nor
   gives a value used once, and, but for a function the checker runs, every
   argument for a binder in the program that holds a code address is closed
   (2.15) and holds no action as it computes. A key the caller passes on
   holds no action there. Any other call stands only in code, in a position
   that runs or is tracked, and never in a type, a `ghost` binding or an
   erased function (LUS4021). It never reduces, and gives new values that
   only its result type speaks of: two calls of `memory.allocate` give two
   addresses. In a tracked function a call of an action that runs is
   LUS4021, and a call of a function that runs and is no action is a term.

   A constructor application is no call. So an instance of a trait is a
   value form (2.15) and no action, and a projection of it reduces to that
   field: `memory.malloc.Owned` stands in a type. A former applied to an
   action, `Kept(odd)`, only mentions it.

   A call through a function value that is not known is no term: it is
   bound in front of its statement (2.7) and gives a new value. Two
   exceptions:

   - A function value held at `ghost` is closed, so a call through it is a
     term unless its type takes or gives a value used once. So is a call
     through a `ghost` field of any value.
   - A binder held `linear` or `free` of a top-level definition, a declared
     function, a function type or a lambda, whose type takes and gives
     nothing used once, is a term where the type of its function calls
     through it: a later binder's type or the result holds a call whose
     callee is that binder. Such a call stands in that type and in the body,
     and binding it gives that call:

     ```
     apply = function (k: function (x: u64) -> u64, x: u64) -> (value: u64, same: value == k(x)) {
         value = k(x);
         (value)                    // `same` is `.Reflexivity`
     };
     ```

     Each call of `apply` gives `k` what may stand in a type: a definition
     or a lambda that runs no action and ends, a `ghost` function value, a
     key, or such a binder of its own. An action, a function value not known
     or one that may not end is LUS4021 or LUS5003. A call of another
     function given the binder, `h(k)`, is no call through it.

   A call of a tracked function is no term. A function that calls through a
   function value still reduces when given a known one: `twice(f =
   successor, n = 1)` is `3` in a type.

   A declared function that runs and neither takes nor gives a value used
   once is a function of its arguments, so an effect takes a token, the
   `Host` (4.2). A token given where a value must exist is LUS4001.

### 1.4 Universes

`Type` has levels, inferred and never written. Each `Type` stands for an
unknown level, and checking collects constraints `a + k <= b`. A `Type` used
as a value of a `Type` lives one level up, and a type at one level is a type
at every level above. A `type` is at least at the level of every field of
its constructors; its parameters do not count. The types the checker writes,
of a binding left to inference, a parameter left out or a cell, count as the
program's.

There is a **lowest level**, below every level, put only where this section
says: the content `P` of `Invariant` is at it (4.8). A constraint that goes
up a level into a level at most the lowest one closes a cycle.

**Blocks.** One cycle of forward declarations, with each statement between a
declaration and its definition that mentions the cycle, is one **block**;
any other top-level statement is a block of its own. A block is polymorphic
in its levels as one. A mention inside the block, `Self`, a recursive call,
a member of the cycle or a local `type`, stands at the block's levels. Any
other mention, by the program or the checker, is an **instance**: new
levels under the block's constraints. Levels are erased, so every instance
runs as the one definition. So `Z = X; W: Z = Z;` passes, and `List(u64)`
and `List(Type)` share no level.

The **constraints of a block** are those its terms need, with the types the
checker wrote. They go up a level around no cycle (LUS2006). A level that
only a proof or only a lemma's body names is the block's to choose. The
levels that the type of a cell of static memory names are **levels of the
program**, one at every mention, and the constraints of the whole program go
up a level around no cycle (LUS2006). A block's levels are the least that
refuse no program.

**Variance.** Each level of a block is, by where its terms name it, a
mention of the block itself not counting:

- *irrelevant*: only in a proof, in the sort, the parameters or the indices
  of a `type`, or at an irrelevant level of another mention. Every level of
  an `external` is irrelevant;
- *binder*: only in the types of the leading binders of the function a
  definition's body is. It is irrelevant in a call that gives every argument,
  and invariant elsewhere. The global of a `type` statement is its former
  applied to its parameters, whose binders are read nowhere;
- *covariant*: only as a sort at a covariant place: the body of a
  definition, the type of a field, the result of a function type at such a
  place, or a covariant level of another mention;
- *invariant*: anywhere else.

Two calls of one definition are one where their arguments are one and their
levels that are not irrelevant are equal, binder levels aside where both
are calls; those equalities join the constraints. Only otherwise do they
unfold. Two mentions of a `type`, its former or a constructor are one where
their arguments and their invariant and covariant levels are one, and one
fits another where its covariant levels are at most the other's. A lemma is
compared by its body, though no call of it unfolds.

A function type or a tuple type stands at the `max` of the levels of its
parts, as Lean's `max u v`: the least level that far above each, and the
lowest level for none. A term fits the type asked of it where its own type
is that type at levels as low or lower, a function type by its result.
Conversion makes two sorts it meets one level. A mark on `Type` does not
change its level, and belonging to `c Type` is by class (rule 2 of 1.3), not
by conversion. `proposition Type` has levels as `Type` has. No sort is
impredicative. The equality a `cast` is along, and its `ap`, add no
constraint: they are at every level, as in CIC^obs (1.5).

### 1.5 Conversion and equality

Two terms are **convertible** when computation brings them to one form, up
to the rules below. Computation unfolds a definition, takes a `match` on a
constructor, calls a lambda, reads a field written out, and reduces the
externals of 2.15 on literals. The names of binders, their defaults, which
are implicit and whether an entry is named are not compared; a mark is part
of a type.

**Eta.** `f` converts with `function (x) { f(x) }`. A value of a tuple type,
or of a `type` of one constructor and no index other than a quotient,
converts with that constructor applied to its projections, where there is a
field. A type of one constructor with no field, or a tuple type of none, has
one value, which every value of it is: `u: Unit` is `Unit.Unit`.

**Propositions.** Two proofs of one proposition convert. Conversion skips
arguments, fields and items declared of a proposition, compares two
`match`es on proofs of one proposition by motive and branches only, and
compares two closures of one body by their captures, skipping those whose
type is a proposition. Two `match`es of one term that do not reduce are one
where they wait on the same value and read the same of their scope, a
variable read only through fields being compared at those fields.

**Lemmas.** A function whose result type is a proposition is a **lemma**. A
call of it never unfolds: what uses it depends on its type alone.

**Tokens.** Two values of an `external` former of `tracked Type` none of whose
binders has the sort `tracked Type`, such as `Access`, `Allocation`, `Shell`
or `Stake`, convert. Each is still used once.

**Equality.** `Equal(a, b)` at `T` is a proposition computed from the head of
`T`, by the first row that applies:

| `T` | `Equal(a, b)` |
|---|---|
| a function type `function (x: A) -> B` | `function (x: A) -> Equal(a(x), b(x))` |
| `proposition Type`, or any sort where `a` and `b` are propositions | `(to: function (p: a) -> b, back: function (q: b) -> a)` |
| a proposition | `Unit` |
| `FixedInteger(sign, width)` | `Equal(natural(a), natural(b))` where `sign` is unsigned, `Equal(integer(a), integer(b))` where it is signed or not known |
| a tuple type | the tuple of the equalities of the fields, each under the earlier ones |
| a `type`, `a` and `b` written with one constructor | the tuple of the equalities of its fields, each under the earlier ones |
| a `type` of one constructor, `a` or `b` not written with it | the same, that side read by **Eta**, whatever indices the constructor refines |
| a `type`, `a` and `b` written with two constructors | `Empty` |
| `Quotient(r, T = U, objective = o)`, `a` and `b` written `.Class(u)` and `.Class(v)` | `Equivalent(r, u, v, T = U, objective = o)` |
| `Type`: two function types of one kind | the equality of the parameter types, and under it of the result types; `Empty` for different counts of parameters |
| `Type`: two tuple types, a some-type among them (2.13) | the equality of each field type, under the earlier fields cast; `Empty` for different lengths |
| `Type`: two function types of two kinds | `Empty` |
| `Type`: two different formers, or a former and a function type, neither a proposition | `Empty` |
| `Type`: two applications of one former | a proposition whose projections give, for each constructor, the equality of the types of its fields |

A field whose type mentions earlier fields is compared as CIC^obs compares a
dependent pair: the field of `a` is cast along `ap` of its type over the
earlier fields, and is equal there to the field of `b`. Where a side is
stuck the equality is stuck, but at a type of one constructor. Two function
types are of one kind where conversion makes them one, and where a computed
class is not known yet their equality stays as written. Integers are
compared by their numbers, injective at a fixed width, so an `Equal` of two
words and one of their numbers convert. Floats, addresses and arrays are
compared as the types they stand for (2.10, 2.11). Any other two equalities
are compared by their arguments.

`.Reflexivity` proves `Equal(a, a)`. Two proofs of one equality are one,
which the K rule of 2.6 rests on. Function and propositional extensionality
are proofs, not externals: `same: Equal(f, g) = function (x) { add_zero(x)
};`.

**Quotients.** `Quotient = type (T: Type = _, Related: function (a: T, b: T)
-> proposition Type, objective: Objective(T) = _)` of the prelude is the
values of `T`, where related values are one. `.Class(value)` makes one, held
as its value with no tag (5). Two classes are equal where their values are
`Equivalent(Related, u, v)`, the least equivalence that holds `Related`, a
`proposition type` of the prelude with the constructors `.Step(related)`,
`.Same`, `.Back(forth)` and `.Through(first, then)`. `.Through` holds a
value no index fixes, so both ask `Objective(T)` (rule 4 of 1.3). `.Class` is
no record: no eta, path or index unification reads it, and two equal classes
say nothing more of their values (3.2). Only a `match` reads the value, and
its result is one for related values (2.6).

**Cast.** `cast(A, B, e, x)`, with `e: Equal(A, B)` and `x: A`, is a
primitive value of `B` that computes on the types and the value: between
function types, a lambda casting its argument back and its result forward;
between tuple types, or between applications of one `type` on a value
written with a constructor, field by field; on a quotient, the class of the
cast value; between propositions, the value. It compiles to its value. A
`match` on a proof `e: Equal(a, b)` whose motive is a type, whose one branch
refines a variable `b` to `a`, and where nothing else in scope names `b`, is
`cast(F(a), F(b), ap(F, a, b, e), branch)`, and the same the other way. The
prelude's `cast(Family, value, equal)` is such a `match`.

**Ap.** `ap(F, a, b, e)`, with `F` a function of one binder to a sort `S`,
proves `Equal(F(a), F(b))` at `S`. It has no level of its own and adds no
constraint (1.4). Only the checker writes it, for the casts it writes.

**Cast-Reflexivity.** Where `A` and `B` convert, `cast(A, B, e, x)` converts
with `x`, whatever `e` is. A projection or a `match` on a constructor under a
cast that does not compute reads through it, as indexed types below say.

**Indexed types.** A constructor whose result fixes an index holds the
equality of that index with the index of the value. Where the program builds
it, that equality is `.Reflexivity`, and nothing is written. A constructor
at an index equal to that one but not convertible with it is a constructor
under a `cast`. A `match` takes a constructor's branch where the indices of
the value convert with those the constructor fixes, its fields cast along
the equality, and a path reads a field the same way (2.10). Such a type has
no eta. A `match` on a value of a type of one constructor that is a proof or
has no field is that constructor's branch once the indices convert, whatever
the value is: with `p: Equal(a, a)`, `match p { .Reflexivity { v } }` is
`v`. Comparing indices there solves no unknown.

**Arithmetic.** Two `Natural`s, or two `Integer`s, convert where they are one
linear form, a constant plus atoms with coefficients. Literals and `.Zero`
are constants, `.Successor(m)` is `m + 1`, `.NonNegative(m)` is `m` and
`.Negative(p)` is `-(p + 1)`. `+`, the `-` of `Integer`, `signed_difference`,
`integer_negation` and a `*` by a closed number are read as such, and
`natural_difference(a, b, p)` is exactly `a - b`: its proof `p` of `b <= a`
rules out truncation (2.12). Anything else is an atom, compared by
conversion. The rule reads no hypothesis: `Array(T, a + b)` is `Array(T, b +
a)`, while `Array(T, n)` against `Array(T, m)` with `Equal(n, m)` in scope is
a `cast` (3.4).

**Rules of computation.** A definition whose type is a function to
`Computes(lhs, rhs)` of the prelude is a lemma and a rule: where two values
differ and one matches `lhs`, it is read as `rhs` and the two are compared
again. `lhs` is a call of a definition on patterns: parameters of the lemma,
each appearing, constructors or calls on patterns, and literals, a `Natural`
literal matching `.Zero` and `.Successor`. A parameter that appears twice
matches where its two values convert. A rule does not fire in evaluation;
conversion and the procedures of 3.1 and 3.2 read stuck calls by it. It
computes only in the definitions declared after its lemma. A lemma whose
type or proof reaches, through the definitions and types it names, a
definition declared after it, or one not written yet, is LUS2051. A rule is
also refused, LUS2051, unless it keeps conversion decidable:

- it ends: `rhs` is below `lhs` in the recursive path order with multiset
  status, where a definition is above every one defined before it and
  constructors and literals are below every definition;
- it overlaps no other rule: no term matches two left sides, and no left
  side holds a call of the head of another rule;
- it joins the definitions: where `lhs` computes to a `match` on a
  parameter, at each constructor of it `lhs` computes to a value that
  converts with `rhs`, the rule read at the smaller instances; with no split,
  what `lhs` computes to converts with `rhs`.

**A bound.** The checker compares within a bound of the compiler. A
comparison that reaches it is refused with an error that says so, never
accepted.

## 2. Syntax

### 2.1 Grammar

```
file    ::= stmt*
stmt    ::= [attrs] [public] name = expr ;               a definition (top level only)
          | [attrs] [public] name : expr = expr ;        a definition with a type (top level only)
          | [public] name : expr ;                       a forward declaration (top level only)
          | [public] external name : expr [= string] ;     a declaration (top level only), with its C symbol
          | ( field, ... ) = expr ;                   names from a module (top level with public; a block without)
          | pattern = expr ;                          a binding (blocks only)
          | mutable name step* = expr ;                   a write (blocks only)
          | name : expr = expr ;                      a binding with a type (blocks only)
          | pattern = expr else { branch* } ;         a binding with exits (blocks only)
          | expr ;                                    a statement (blocks only)
attrs   ::= # [ attr, ... ]                           how a definition is compiled (section 2.2)
attr    ::= name [ ( expr, ... ) ]
block   ::= { stmt* [ expr ] }                        the last expression has no ;
expr    ::= prefix* operand | expr operation expr
prefix  ::= mark | constant                              in this order, each at most once
mark    ::= free | linear | ghost | tracked | proposition
operand ::= primary postfix*                          no postfix after a primary that ends in }
postfix ::= ( arg, ... ) | step | . pointer
step    ::= . name | . dereference | [ expr ]
primary ::= Type | self | Self | name | number | string | _ | . Ctor
          | ( binder, ... )                           a tuple type
          | ( arg, ... )                              a tuple value
          | [ expr, ... ] | [ expr ; expr ]           a list or an array value
          | block
          | [mark] type [name] [ ( binder, ... ) ] { ctor, ... }
          | [mark] function [name] ( binder, ... ) [ -> result ] [ block ]
          | function ( field, ... ) block             a lambda
          | match expr { branch* }
          | loop [name] ( state, ... ) [unbounded] block
result  ::= expr | ( given, ... )                     a tuple type, whatever its first entry
given   ::= binder | name                             a bare name gives a parameter back
binder  ::= name : expr [ = expr ]
arg     ::= expr | name = expr
field   ::= [public] pattern | [public] name = pattern
ctor    ::= [public] Ctor [ ( binder, ... ) ] [ : expr ]
state   ::= name [ : expr ] [ = expr ]
branch  ::= pattern block
pattern ::= . Ctor [ ( field, ... ) ] | ( field, ... ) | name | _
          | pattern | pattern                         an or-pattern
          | pattern as name
operation      ::= * | / | % | + | - | < | <= | > | >= | == | !=
```

`;` ends a statement and a definition, whatever its expression ends in; the
last expression of a block has none and is its value (2.7). `,` separates
the entries of a list, and one trailing `,` is allowed. `:` introduces a
type, and `=` a value or a pattern. The grammar leaves these to rules:

- **`#[`** opens a list of attributes, before a definition at the top level
  only.
- **A mark** is a mark wherever it stands, before any operand, a `match` or
  a block included; what it may stand on is section 1.2. **Prefixes** bind
  tighter than an operator and looser than a postfix: `constant f(x) + y` is
  `{ constant f(x) } + y`. `constant` before a type is the type of its
  computed values, and before any other expression computes it (2.15).
- **`(`.** The first entry decides, by its tokens: `name :` starts a tuple
  type, whose entries are all binders; anything else starts a tuple value or
  a pattern. Mixing the two is a syntax error. A value of one entry is `name
  = expr` or `(name)`, the field `name` given the variable of that name
  (2.13); any other `(e)` is an error, since `{ e }` groups. A pattern of one
  entry is `(name)` or `(name = pattern)`. `()` does not exist.
- **A result.** After `->` a parenthesized list is a tuple type whose
  entries are binders or bare names of parameters, a field of that name and
  type (2.5): `-> (host)`. A bare entry that names no parameter is LUS2036.
  Nothing continues the list after it.
- **`name =`** at the start of an entry is a label; `==` is another token.
- **`.`** where an operand or a pattern is expected starts a constructor.
  After an operand it is a field step, `.dereference` or `.pointer` (2.10).
  `.pointer` is not a step of a write or of a pattern.
- **No postfix follows a primary that ends in `}`**, so a computed function
  is bound before it is called: `h = compose(f, g); h(x)`.
- **`[`** starts a list `[a, b]` or an array `[e; n]` where an operand is
  expected (2.11), and an index after one.
- **`function`.** After `function [name] (`, an entry `name :` starts a
  binder list; any other first entry starts a lambda. `)` then `{` is a
  lambda with no parameter without a label, and a function with no value
  with one. `)` then anything but `->` or `{` is the type `function ()`. A
  lambda and a function type have no label.
- **`...`** may be the last entry of the binder list of the function type
  that is the whole type of an `external`, not marked `ghost` or `tracked`.
  It declares a C function that takes more arguments than it names (5).
  Anywhere else it is LUS0001.
- **A binding** `pattern = expr ;` is read by the first `=` at the depth of
  the block. A statement that starts with `mutable` is a write: a path, `=`
  and a value (2.7). A path is not a pattern. At the top level a tuple
  pattern is a pattern on a module (2.9), and a write is LUS0005.
- **A branch** is a pattern and a block, with nothing between branches.
- **Operators** bind in three levels, tightest first: `*` `/` `%`; `+` `-`;
  the six comparisons. The first two are left associative; comparisons do
  not chain. A prefix binds tighter than every operator, so a mark on a
  comparison is written on a block, `ghost { 0 < count }`. Section 2.12 says
  what an operator is.
- **A part.** Where a `Part` is expected, `1` and `m/n` with two numbers are
  literals (2.10).
- **`_`** is a hole in an expression (2.3), ignores a field in a pattern
  (2.6), and is a binder or a result field with no name in a signature
  (2.3).
- **`as`** names the pattern on its left, in any pattern but the scrutinee.
- **`public`** stands before a whole entry of a field list, at the top level
  only; in a block it is LUS0005.

**Messages.** A syntax error says "found `t`, expected ...", but these:

| Written | Message |
|---|---|
| `(e)` | a list of one entry is not a value: write `{ e }` |
| `name : e` in an argument list | an argument by name is `name = e` |
| `[a, ..rest]` as a pattern | write `.Prepend(a, rest)` |
| `x.f = e;`, alone or nested in a pattern | a path is not a pattern: a write is `mutable x.f = e` |
| `mutable x.pointer = e;` | `.pointer` is no step of a write: a write goes to a place |
| `as` after the scrutinee | put `as` on the branch |
| `->` after the states of a `loop` | a loop has no result type: the binding does |
| `;` after a constructor | constructors are separated by `,` |
| `public (a, b) = e;` | `public` goes before each name |

There is no `?`, `return`, `if`, `while`, `for`, `break`, `continue`,
mutability mark on a binder, shadowing, `:=`, operator overloading, operator
of bits (2.12), `!`, `&&` or `||` (a test is a `match`, 2.12), implicit
destructor or copy, unwinding, or instance search.

**Tokens.** A source file is UTF-8, and ASCII outside comments and strings.
White space only separates tokens.

- The punctuation is `(` `)` `{` `}` `[` `]` `,` `:` `;` `.` `=` `==` `->`
  `=>` `*` `/` `%` `+` `-` `<` `<=` `>` `>=` `!=` `|`, the longest token
  winning. `=>` is always a syntax error. `|` stands only between the
  patterns of an or-pattern. A character that starts no token is LUS0002.
- A comment runs from `//` to the end of the line.
- A name is a letter or `_`, then letters, digits and `_`. Names are
  case-sensitive, and case means nothing else. `_` alone is the hole.
- The reserved words are `Type`, `type`, `function`, `match`, `as`, `else`,
  `loop`, `unbounded`, `public`, `external`, `self`, `Self`, `constant`,
  `free`, `linear`, `ghost`, `tracked`, `proposition`, `pointer`, `mutable`
  and `dereference`. None can be a name or a field. `pointer` and
  `dereference` stand after a dot only, `proposition` before `Type` and
  `type` only, and `mutable` at the head of a write only.
- A number is decimal digits. A `-` right before the digits where an operand
  starts makes a negative literal (2.11); after an operand it is the
  difference, so `x -1` is `x - 1`. `-`, white space, then digits where an
  operand starts is a syntax error.
- A string is between `"` and `"` on one line, with the escapes `\n`, `\t`,
  `\\`, `\"`, `\0` and `\xHH`. A string not closed on the line it starts on
  is LUS0003, and any other escape LUS0004.

### 2.2 Definitions

`name = expr;` binds a name, and is not recursive: inside it `self` names
the `function` or `loop`, `Self` the `type`, and a label after the word an
outer one (2.4, 2.5, 2.14). These are in scope in the body only, not in the
parameters, the result type or the start values of the states.

For mutual recursion, a forward declaration `g: T;` precedes the definition
of `g` in the same file, and within its cycle `g` is read as the self name.
A forward declaration with no definition in its file is LUS1006, and a name
defined twice in one file is LUS1007. The name is `public` when the
declaration or the definition says so. A cycle is one
block of levels (1.4).

A top-level name is in scope from the statement after its definition, or its
forward declaration, to the end of the file, and may be mentioned any number
of times.

**Attributes.** `#[name, ...]` says how a definition is compiled, or how the
values of the type it defines are laid out. The checker reads nothing of an
attribute of compilation. An attribute of layout fixes the layout of the
type (5), and so may change which reads of memory are accepted, and nothing
else. The attributes:

- `inline`, `noinline`: every call of the function is inlined, or none is;
- `cold`: it is called rarely, so its code is laid out apart and its calls
  taken to be unlikely;
- `tagged(W)`, of layout, `W` one of `u8`, `u16`, `u32` and `u64`: the type
  has the tag shape with a tag of `W`, where the niche shape would apply
  (5).

The first three stand before a definition of a `function` with a body that
runs, take no arguments, and apply to the code of each instance (2.15), not
to the lambdas inside. `tagged` stands before a `type` that needs a tag
(3.3) and is not `ghost` or `tracked`, and its `W` must hold the number of
the last constructor. A name that is no attribute is LUS1014. An attribute
elsewhere, with wrong arguments, or `inline` beside `noinline`, is LUS1015.

**Declarations.** `external name: T;` declares a name with a type and no
body, which the checker assumes. `external name: T = "symbol";` names its C
symbol, letters, digits and `_` and not first a digit (else LUS0001);
without it the symbol is the name. Two declarations may name one symbol.

**Declared functions** are of the three kinds of 1.2. One that runs is an
instruction where the backend's table has it, as the externals of
`fixed_integers.lus` behind the operators are, and otherwise a C symbol
whose prototype section 5 states; one symbol has one C type (LUS6006). A
declared `tracked function` produces nothing at runtime: its call counts its
arguments and moves tokens, as `leak` does (4.2). A declared erased function
is a lemma or a specification function, as `natural`. An erased or a tracked
function has no address: used as a value where it runs, it is LUS4002.

**Declared types.** A declared type or former writes its class in place of
`Type`: `external Byte: free Type`, `external Pointer: function (T: Type) ->
free Type`. A bare `Type` there is LUS2017, "declare the class". A declared
`free Type` or `linear Type` is a layout of the backend's table, or LUS6009;
a `tracked Type` is a token and a `ghost Type` is not counted, neither with
bytes. A `match` on a value of a declared type is LUS2013.

A type whose bytes the program handles is defined, not declared: a C struct
that crosses by value is a `type` with the same fields in the same order
(5). An opaque C type is a `ghost Type` behind a `Pointer`, and a function
declared to return one by value is a false prototype. `Text`, `external Text:
free Type`, is the bytes of a string ending in a zero byte, with no size of
its own, so it is held behind a `Pointer`; `Pointer(Text)` is `char *` (5).

**Declared values.** A declared value in the program is an address,
`external UART0: Pointer(u64);`, given by the linker; section 4.2 says what
gives the right to use it. A declared value of any other `free` type is
LUS2031, since each mention would be a hidden load: what a symbol holds is
declared by its address and read through it. A declared value of class
`linear` or `tracked` is LUS2031, a value used once from nothing, and so is
one of type `Empty`. A declared value of class `ghost` is an erased
constant. A declared function whose result is `Empty` states that its
binders never hold together, which is how two tokens that exclude each other
are stated; it is false where they can. A function that runs and never
returns is not declared to `Empty`, since its binders hold: `exit` gives an
`Exited` (4.2). A declaration takes no mark: a number only the checker reads
is a `Natural` (3.3).

**The top level.** Nothing runs at the top level. A definition of class `free`
there is computed by the checker as `constant` computes (2.15), written
`constant` or not, with its type written (2.11). A call that is no term (rule
6 of 1.3), at any depth of the value, is LUS4021, and a value the checker
cannot compute, as a call of a declared function with no equation, is LUS2029.
A definition of class `linear` or `tracked`, by the type as applied, is
LUS2031: a module hands out a resource through a function. A mention of a
top-level definition that is not a function is its value form, never a call
(5). A cell of static memory is defined at the top level by `memory.static`
(2.15); its name is the address of the cell.

### 2.3 Application and implicit parameters

**The callee.** A callee is what a list of entries is applied to: a function
value, a constructor, a type former, a tuple type, or a `loop` at its entry
and at each `self`. It is either:

- **erased**: an erased function (1.2), including a field or a binder of an
  erased function type, a type former, or a constructor or tuple of a type
  of class `ghost`;
- **counted**: a function that runs, a tracked function, a constructor or
  tuple of a type not of class `ghost`, or a `loop`.

The class of a type is read at its declaration, `T: Type` counting as
`linear`, so the constructors of `Option` are counted callees at every
`Option(T)`, and those of the `ghost type` `List` erased ones. A module is
neither: its fields are named in any order (2.9).

**Written and implicit.** A binder is **implicit** if and only if its
declaration writes a default: `= _`, found by the checker at each call that
leaves it out, or `= e`, which the call then gets. Every other binder is
**written**. At a counted callee a written binder is **named**, `name = e`
or the bare `name` for the variable of that name; at an erased callee it is
**positional**, in the order of the declaration. An implicit binder is left
out, or given by name after the written ones. A bare name never fills an
implicit binder.

A written binder that runs is never left out, and an entry given twice is
an error (LUS2055). A written binder that does not run may be left out, and
is then found as a `= _` one is. Entries by name may come in any order, and
run in the order written. A constructor or tuple of one entry may write
`(name)`, and a constructor whose entries are all left out may be written
bare, `.Yes`. A function call keeps its parentheses: `open_heap()`.
Entries written the other way, by position at a counted callee or by name
at an erased one, and an implicit entry before the written ones, are read
as if written so: entries by position fill the written binders in order.

An entry by name that names no binder of the callee is LUS2009, and so is a
name that the binders of a lambda give twice. More entries by position than
there are binders for them, or fewer where none may be left out, are
LUS2008, at a call, a lambda, a tuple value, a `type` with parameters and a
pattern alike. A call of a value that is not a function is LUS2010.

```
public get = function (
    T: free Type = _, A: ghost Allocator = _, instance: A.Instance = _,
    vector: Pointer(ArrayList(T = T, A = A, instance = instance)),
    held: ghost ArrayList(T = T, A = A, instance = instance) = _,
    read: Access(vector, held, part = _) = _,
    index: u64,
    in_bounds: index < length(held.items) = _,
) -> (got: T, same: got == nth(held.items, index, in_bounds) = _, read = _) { ... };

(got = found, same = found_eq) = array_list.get(vector, index = mid);
nth(items, index, in_bounds)            // an erased callee: positional
ArrayList(items, A = mine)              // A is implicit: by name
```

A call reads the roles of the type it goes through: a function given to a
field of another function type is called as that field declares.

**`_` at a call.** `_` in the place of a binder that does not run asks the
checker for it at this call, as `= _` would: `nth(items, index, _)`, `name =
_`. In the place of a token it asks the search. In the place of a binder
that runs it is LUS2021.

**What is left out.** A token, a binder declared `tracked`, is found by the
search of 4.6 alone. Any other binder left out is found by unification with
the arguments, the found tokens and the expected type; then, by its type, by
the decisions of section 3, by the table of instances (4.7), by the search
where it is a fact the search reads (4.6), or by a hypothesis in scope where
it is a proposition of the call (below); then by its default. What is still
open is LUS2002, "cannot infer `name`; write `name = ...`". A binder that
runs is never found. A token the call names for a `= _` binder is checked in
its place, and one at an address proved the same is cast along that proof
(3.4, 4.6). The checker writes calls of its own, for an operator
(2.12) and for what the search builds (4.6), and finds what they leave out
the same way.

**A proposition left out.** A binder is a **proposition of its call** when it
is no key, its type is of class `ghost` and stated of values, and nothing
else in the signature mentions it. A type is stated of values when it is a
`type` or declared former with a parameter or index that is no type, a
`type` with no constructor, a function type to one of these, or a stuck
call of a former declared `-> proposition Type` that takes a value. A type
that takes no value, as `Natural` or `List(T)`, is data and never searched.
Left out and left open by unification, it is answered:

- where its type is a goal form of section 3 with no unknown, by that
  section;
- otherwise, by a **hypothesis in scope** whose type converts with it: an
  erased variable, a field of a record or tuple in scope at any depth, or a
  fact a statement left with no name (2.7). Any proof says the same, so the
  innermost is taken, and finding it uses nothing;
- where its type holds an unknown, at the end of its statement, after the
  tokens: the hypotheses that unify with it answer where they all state one
  proposition, which then fixes the unknown. Where they state several,
  nothing is chosen, LUS2002.

**Defaults.** A default `= e` or `= _` goes only on a binder that does not
run, a key (2.15), or any binder of an erased callee; on a binder that runs
it is LUS2022, since it would be a hidden argument. A token takes `= _`
alone. `e` is elaborated at the declaration under the binders before it,
and at each call that leaves the binder out it is checked against the
binder's type there (LUS2022 if it does not fit): `ArrayList` declares `A:
Allocator = memory.malloc, instance: A.Instance = A.home(.Unit)`, and the
default of `instance` is read at the `A` of the call. A default is put in
where nothing in the call's statement fixes the binder, once the tokens and
hypotheses of the statement are found, and a later statement never changes
what a call took: with `mk = function (n: Natural = 0) -> Is(n)`, `w =
mk();` has the type `Is(0)`. A recursive call takes defaults as any call
does (2.8). The same holds for constructor fields, tuple fields, lambda
binders and loop states.

**Keys.** A key, `name: constant T`, is written at a call as any binder is,
and what is found or written for it is closed (2.15).

**`_` in a signature.** In the type of a parameter, `_` in the place of an
argument of class `ghost` is a new binder with no name: `read: Access(vector,
held, part = _)` takes an access of any part. In the tuple type of a result
it is a field with no name, `-> (piece: Access(element, _))`. A result that
is no tuple has no field to add, so `-> Frozen(at, _)` is an error.

**A written trace where one is found.** A function value whose type writes
the trace of its `Host`, as `puts` gives `Host(.Prepend(.Put(bytes),
done))`, stands where its type is asked with `Host(append(_, done))` instead
(4.2): the checker wraps it in a lambda. The reverse is LUS2001: the trace
of a function whose body finds it is no part of its type, so its signature
must write it to stand where its events are asked.

**Some value of a type.** A `type` with value parameters left out is the type
of some value of it, a **some-type**: `ArrayList(T = u64)` is an `ArrayList`
of `u64` with any `items`, and a bare former where a type is expected leaves
out every value parameter it can. Only a `type` leaves parameters out, and
only value parameters, which a former erases whatever their class. A
parameter that is a type is written, so a former with one is no some-type by
its bare name. A parameter with a default takes it, and those it fixes are
found.

A some-type is the tuple type (2.13) of the parameters left out, as erased
fields in order, then the value in a field named `self`; a tuple type is a
some-type exactly when its last field is `self`. With no parameter left out
it is the type itself. A value of the full type is packed where the
some-type is expected. A path, a pattern, a constructor or the cut of an
access goes through a some-type to its value, and a parameter left out is
reached by its name, `held.items` (2.4). A `Pointer` over a some-type points
to the value only. Where an access to the cell states `.Initialized(value)`,
the address is also a `Pointer` of the full type at the parameters `value`
packs (2.10).

**Lambdas.** A lambda's parameter list is positional (2.5). It lists the
binders its type writes, and binds an implicit one by name when it needs it,
`function (smaller, y = pair) { ... }`; the others are in scope with no
name. So a lambda for a tracked function type whose binders are all implicit
is `function () { ... }`.

**Constructors.** A constructor `.name` takes its type from where it stands,
the expected type or the matched type, with no look-through: `.None` where a
tuple type is expected is LUS2024, as is a misspelled constructor, whose
error lists the type's constructors. A some-type is the one tuple type a
constructor goes through. The parameters of its `type` come from that type:
`.Nil`. Where nothing gives the type, it is written `Type.name`, with `Type`
in scope; `.Some`
with no type around it is LUS2025. A bare name is never a constructor, and
a constructor is no function value: `function (x) { .Some(value = x) }`.

**Unification** is higher-order pattern unification: an unknown applied to
distinct bound variables is solved, and any other equation waits. An
unknown of a value in the program is solved only by what holds where it
stands, not by what a `match` branch taught. Two stuck applications of one
defined function, with only erased unknowns, are unified argument by
argument: at once where every pair is equal, and otherwise as a last step,
the first such equation in the source first, never undone. Unification goes
under `contents` of the prelude, which is injective, including against a
list of `.Initialized` cells. An equation still waiting when the definition
ends is LUS2002 for the oldest unknown left.

**Holes.** `_` in place of an expression is a hole, found as a binder left
out is, and LUS2002 where nothing fills it. It stands in an erased position
only; elsewhere it is LUS2021, whose message gives the value unification
would: "write `head` here". A token is never a hole. A hole whose type is a
function into a goal form of section 3 is decided under its parameters, and
a hole of type `Unit` is `.Unit`.

**Messages.** A message prints a type as written, implicit arguments left
out. Where the two sides of a mismatch print the same, it prints the first
argument that differs, by name, on both sides (LUS2001).

### 2.4 Inductive types

`type (params) { constructors }` is a type, or a former when it has
parameters. Inside it `Self` names the type being defined, and `type Name
(params) { ... }` binds the label `Name` (2.2). A constructor declares its
fields and, optionally, its result type, which is otherwise the type at its
own parameters.

```
public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};

Reach = proposition type (from: Natural, to: Natural) {
    Stay: Self(from, from),
    Step(k: Natural = _, rest: Self(from, k)): Self(from, .Successor(k)),
};
```

A type with one constructor is a record, one with several a variant, and one
with none, `Empty`, has no values. Constructor names belong to their type.

**A `type` in a block.** A `type` bound in a block is a former over the
names in scope it mentions, and the names their types mention, in the order
of the scope, before its declared parameters. The binding, and `Self`
inside, are the former at those names, and a call never writes them. A hole
in such a `type` is decided at its end with the hypotheses in scope (3.1),
and each local its solution reads is a parameter too.

**Parameters and indices.** A parameter is a *parameter*, the same variable
in every constructor's result as written, or an *index*. Once one is an
index the rest are. Inside the constructors only the parameters are names:
a constructor binds its own erased field for an index, as `Step` binds `k`,
and writes its result type.

**The class of a `type`.** A `type` is used once when a field is, and in the
program when a field is, or when it is used once and needs a tag, having
more than one constructor whose result types unify (3.3). So with no field
in the program or used once it is `ghost`. A recursive type starts at
`ghost` and is raised by its fields, so `Natural` above is `ghost`.
A mark before `type` states the class instead:

- `ghost type` sets the class a binder holds it at when nothing is written
  there: every field `ghost`. A binder written `tracked` holds the fields by
  the table below, and inside a value held `tracked` a `ghost type` is read
  by its fields, at any depth. A field written `ghost` is `ghost` there too.
- `tracked type` is a token a module makes: no bytes, no tag, and with a
  private constructor only its module builds or takes it apart.
- `linear type` makes a resource of copyable data.
- `free type` is LUS2018 where a field is used once.

**Taking a value apart.** A field of class `c` in a value held at `m` is held
at:

| held at `m` | `c` is `free` | `c` is `linear` | `c` is `tracked` | `c` is `ghost` |
|---|---|---|---|---|
| `linear` or `free` | `free` | `linear` | `tracked` | `ghost` |
| `tracked` | `ghost` | `tracked` | `tracked` | `ghost` |
| `ghost` | `ghost` | `ghost` | `ghost` | `ghost` |

Building a value counts each argument of a constructor at the class its
field is held at there. A constructor's entries, and a pattern's, follow the
class of its type (2.3, 2.6).

**Parameters left out.** A parameter left out of a some-type is reached by
its name, as a field is (2.3), so a parameter or an index and a field of one
`type` sharing a name is LUS2037.

**Positivity.** `Self` stands in a field only in a strictly positive
position: as the type of the field or the result of a function type, never
a parameter of one (LUS5004). The check is made after formers are unfolded,
over every type of a cycle of forward declarations, the types that mention
one another through the definitions they call being one cycle.

`Self` inside an argument of another former follows that former: a `type`
by whether its body uses the parameter only positively, so `List(Self)` is
accepted; a declared former as its declaration assumes, positive in each
argument of type `Type` but where the library says otherwise. The library's
are the `Give` of a `Trade`, the left side of a wand (4.9), and the argument
of `Splits`, `Objective`, `Capturable` and `NoMask`, which read a property
of the type (2.5, 3.7, 3.8, 4.8). In such an argument the parameters of a
constructor are not read, so `Access(at, .Uninitialized)` with `at:
Pointer(Option(Self))` is accepted, but its fields are. `Self` inside any
other argument is refused.

**Under a `match` that does not reduce**, `Self` may stand in the branches
where no type of the cycle occurs in the scrutinee (nor in the types or
bodies of what it reads, and no constructor of one), in the type of the
`match` or in the hypotheses of its branches, it is no `match` on an
address, and each branch is strictly positive. Then no value being defined
chooses the branch. Any other stuck term that holds an occurrence is
refused.

```lus
(Pointer) = std.memory;

Kind = free type { Number, Nested };
Node: Type;
MailOf = function (k: Kind) -> Type { match k { .Number { u64 } .Nested { Node } } };
Node = type { Node(kind: Kind, box: Pointer(MailOf(kind))) };
```

**Through a definition that calls itself.** A call of a definition is opened
and its body read by these rules. A call of it inside its own body is read
by the parameters it uses positively: those that, with each parameter a
variable, stand only where `Self` may, found by starting from all and taking
away each that fails until none does. A local function is read with the
values it was made with as variables. An argument for such a parameter is
checked by these rules; any other argument holds nothing being defined.
Where the body names a type being defined, it is read once more with each
parameter a variable. So `Rose(count: Natural, children: Tuple(count,
Self))`, with `Tuple(n, T)` a `match` on `n` building tuples of `T`, is
accepted.

### 2.5 Functions

- `function (binders) -> T { body }` is a function with a declared type,
  which `self` names in its body.
- `function name(binders) -> T { body }` also binds the label `name` (2.2).
- `function (binders) { body }` with no `->` is a function with no value.
- `function (patterns) { body }` is a lambda, whose types come from the
  expected type.
- `function (binders) -> T` with no body is a function type.
- `ghost function` and `tracked function` state the kind (1.2).

A `{` after the result type starts the body of the nearest `function`: in
`function (x: A) -> function (y: B) -> C { ... }` the body is the inner one's.
To give the outer one a body, its result type goes in a block or is named. A
function whose result is a type is a type former: unfolded when types are
compared, an erased callee (2.3), and usable in types only.

**The class of a function type.** A function type is `free` when the
function runs: its value is a code address. It is `ghost` when the function
is erased or tracked: a lemma, a family or a move of tokens. A function type
with no `->` runs. `free` and `linear` before `function` state no kind: the
function runs, and the mark is read as on any other type (1.2). A
function type carries the marks of its binders, and two are one binder for
binder, mark for mark, of one kind.

**Tracked functions** take and give tokens and emit no code (1.2): a call
uses the tokens it takes and brings those it gives into scope. One is called
from a function that runs or a tracked function, and calls no action that
runs (rule 6 of 1.3).

**The result.** After `->` a parenthesized list is a tuple type (2.13), and a
bare parameter name in it is a field of that name and type:

```lus
(Pointer, Access) = std.memory;

show = function (at: Pointer(u64), value: ghost u64 = _, read: Access(at, value, part = _) = _)
    -> (copy: u64, same: copy == value = _, read = _) {
    (copy = at.dereference)
};
```

A token taken and not named in the result is used in the body, or it is
LUS4001; a token that comes back changed is a field with its new type. The
body gives the fields it writes, and the others, declared `= _`, are found
where it ends: here `same` and `read`. Where the result is a tuple type of
class `tracked`, the body has no value and the result is found at each exit;
a call of such a function is a statement (2.7).

**A function with no value**, without `->`, gives nothing back: it runs, its
body has no value, a call of it is a statement, and a token it takes does
not come back. Binding its result is LUS2027.

**Lambdas.** A lambda takes its type, and whether it has a value, from
context. Its parameter list is positional: each entry is a name or an
irrefutable pattern (2.7), and the lambda names its binders as it likes. A
call through a function value writes the names of its type there.

A lambda that runs captures erased variables only: a mention of a variable
of the enclosing scope held `free`, `linear` or `tracked` is LUS4004. What it
needs of the program goes in as explicit state (4.5), so a lambda is a code
address and nothing of the program stands behind a function value. A key is
not a variable of the program (2.15): a lambda may mention one, and is
compiled once per value of the keys. A lambda where an erased value is
expected is erased and only mentions what it names, of any class. A lambda
for a tracked function type lists the binders a call writes (2.3); every
outer variable it mentions is erased there, no outer token is used, its
tokens are its binders and each reaches exactly 1, and its result is found
where its body ends.

**What no lambda captures.** A lambda captures no variable whose type
`Objective` refutes or does not decide (3.8): an `In`, an `Acquires`, a
`Releases`, or a type with one in a field. Such a mention, in the body or in
what the checker solved there, is LUS4028, in a lambda of any kind and in a
function of any kind. The lambda takes the fact as a binder instead.

- What a lambda captures is a path, as a use is (2.10): naming `pair.n`
  captures that field alone.
- The type is judged by 3.8, what is captured held at `ghost`, so a token in
  it gives no fact and counts as objective.
- A part that judgment does not decide, a type variable of any sort, an
  application of a variable or a stuck call, needs the fact `Capturable(P)`
  or `Objective(P)` in scope. A call with a known `P` decides it as a hole,
  so only a generic definition writes it.
- What the lambda binds inside counts as its binders do, and a mention in a
  type position is no capture: the type of a binder, of a lambda or of a
  local function, a result type, the motive and branch hypotheses of a
  `match`, and the types of a `cast` and the family of an `ap`. A hole
  decided inside mentions only what its goal and its hypotheses mention
  (3.1).

So a function value is objective, and goes to another thread as it is.

**Capture by the result.** An erased lambda, of class `ghost` (1.2), whose
result is objective, decided under its binders, may capture anything of its
scope: it holds at every view, since its argument and its captures hold at
the join of the view it is used at and the view it was made at, and what it
gives holds at every view (4.10). So a refutation, `Not(P)`, captures freely.
A lambda that runs captures by the rules above even where it gives a
proposition, since it acts at the view of the thread that calls it.

```
// in scope: seen: In(v), and a token At(At(Inner, v), w)
atomic.at_step(step = function (held = stamped) {
    atomic.at_elimination(saw = seen, kept = stamped);    // error: `seen` is an `In`, a fact of the thread that holds it (LUS4028)
}, Q = Inner);
```

**`self` in a lambda.** A lambda binds no `self`: inside it `self` is the
innermost enclosing `function` or `loop`. A lambda's body is never in tail
position (2.14), so `self` naming a `loop` inside a lambda is LUS5002.

**Recursion.** A function that calls itself, through `self`, a label or a
forward declaration, ends: structurally on a parameter or a written `fuel`,
or by a measure the checker finds (2.8, 2.14). A tracked function ends,
whatever it calls.
### 2.6 `match`

`match e { branch* }` is the dependent eliminator. A branch is a pattern and
a block (section 2.7); there is no `=>`, no `,` between branches, and no
written result type. In each branch the indices of the scrutinee's type are
unified with the constructor's result type, and the equalities found are
applied to the whole context (Agda style, with the K rule). A `match` with
no branches is allowed when no constructor fits (`match e { }` with
`e: Empty`). A `match` on an `Exited` is an error (LUS2042): one is only
given back (section 4.2).

**Unification.** The indices give a list of equations, left to right. Each
step takes the first equation that a rule fits, reading each side in weak
head normal form (1.5) and up to conversion; a proof that 3.1 decided is
read by its goal. The rules, in the order they are tried:

- Two sides that convert: the equation is dropped (K).
- A variable against a term that does not mention it, both of one type,
  where the variable is a field of the constructor or a local with no
  definition: it is solved, and the solution applied to the other equations
  and the context. Of two variables, the one bound later is solved.
- An equation at a type of one value (a claim, a token, a constructor of a
  type with no other and no field, or a tuple of those) is dropped (1.5).
- A variable against a term that has it under constructors only: no unifier.
- One constructor applied twice, or two tuples of one type: an equation per
  pair of fields, appended in order. A closed `Natural` counts as `.Zero`
  or `.Successor`.
- Two different constructors of one type: no unifier. Two constructors of
  two types fit no rule.

No unifier omits the constructor, whatever was left open before it. When no
rule fits, the equations left are hypotheses of the branch with no name,
`Equal(natural_sum(a, b), .Successor(n))`, in order; one whose two sides
have different types is dropped. In a branch with an equation left, the
fields are bound and the scrutinee is not refined. The same procedure
answers rule 5 of 1.3 and the question of 3.3.

So coverage is unification alone: an omitted constructor needs no branch,
and every other one does (LUS2014). A branch for a constructor that
unification omits is an error (LUS2003). A row that earlier rows already
cover is accepted, and is no code.

A branch its hypotheses refute closes with `absurd()`, the prelude's
`function (T: Type, e: Empty) -> T`, whose erased `e` 3.1 decides from
those hypotheses. It compiles to nothing (rule 5 of 1.3), and its result is
of a class not known, so it stands in a type and in an erased function too
(rule 6 of 1.3).

**The motive.** The result type is the expected type. With none, it is an
unknown made outside the `match`, which a branch solves when the type of its
value mentions nothing the branch bound or refined; otherwise the error is
"cannot infer", and the binding declares its type.

**Refinement.** In each branch the scrutinee is its constructor in the whole
context. A name or a path is refined as it stands. Any other expression `e`
is first a binding with no name: its occurrences in the expected type are
read as that binding where the abstracted type still checks (where it does
not, a type mismatch names what stayed unrefined), and in the branch the
binding is the constructor, not its value. A name bound to a value is that
value (section 2.7), so after `B = pair(n).bottom;` the branch
`.Successor(b1)` of `match B` refines `pair(n).bottom` too. A call that is
no term stands in no type; a hole reads it as the call, with the hypothesis
of the branch (3.1).

**A known value.** Where the scrutinee is a binding whose value computes to
the constructor of the branch, or to a tuple, each field the branch binds is
that field of the value, not a new value: after `s = Natural.Successor(x);`
the branch `.Successor(p)` of `match s` has `p` as `x`, and a closed
`Natural` above zero is `.Successor` of its predecessor. Any other scrutinee
binds its fields as new values.

**The hypothesis of a branch.** Every branch has an erased hypothesis with no
name, `Equal(e, .C(fields))`, read by 3.1, 3.2 and the casts of 3.4; a
branch whose unification left equations has those instead. A field matched
by `_` or left out gets a name the program cannot write, so the hypothesis
can mention it. The hypothesis is about the value the scrutinee had before
the branch: a write in the branch does not change it. The kernel types `e`
again (a call that is no term is refused only by its typing, rule 6 of 1.3)
and reads the rest by value.

**Usage.** A `match` on a value in the program is one use of it, whatever
its constructors; each field it binds is held at the class of section 2.4.
A scrutinee that is a call that is no term is bound first (section 2.7). A
catch-all branch does not take the value apart: its name is the scrutinee.
Usage is counted per branch, and the branches agree.

A `match` with no branches agrees with any usage and any tokens: control
never gets past it. A branch that ends in one is a path like any other up to
there, and only what it leaves unused at that point is excused. A `match`
whose every branch never returns excuses what all of them leave, and the
tokens they took are owed to no one.

**A path that gives an `Exited`.** The end of a path whose value is an
`Exited`, or holds one in a field at any depth, is also an end control never
reaches (`exit` never returns, section 4.2). The value is made, and what
making it reads counts, but it is never given: a token it asks that no token
answers is owed to no one, and the values used once, tokens and cells of
locals in scope there are excused. The end of a path is the last expression
of a block, of a branch, of a branch after `else`, and an exit of a loop
(section 2.14). Elsewhere an `Exited` is a value used once: `exit(status =
1);` drops it (LUS4001).

**A `match` on an address.** `match p { ... }` with `p: Pointer(T)` takes
apart the value in the cell at `p` where it lies. `T` is a `type` with
constructors (otherwise LUS2013).

- It reads the tag (3.3), and nothing else, through the access at `p`, at
  any part, with the content `.Initialized(v)`; a content no step brings to
  `.Initialized` is opened first (section 4.6). With no access at `p` it
  reads the tag through a shell, where 2.10 allows it. It takes nothing, and
  the access must be one no earlier statement on its path took.
- The scrutinee is `v`, erased. Each branch refines `v` with
  `Equal(v, .C(fields))`, so the access states `.C(fields)` there. A `v`
  that is not a name, a path or a constructor is LUS2013: no branch could
  say which constructor the cell holds.
- The fields bound are those of `v`, held at `ghost`. A field in the program
  is reached in place by its path, `p.f` (section 2.10).

It is one load of the tag and a jump; where `T` keeps no tag, no
instruction.

**Tokens.** A token leaves a branch as a token of the scope outside (its
type names only what is in scope where the `match` starts) or in the value
of the branch.

- The first branch that falls through fixes the tokens every other branch
  leaves; each is asked at the end of the others, as a call asks a found
  binder (section 4.6). An outside token still unused at its own path is
  that token, not another of its type. A token one branch leaves and another
  does not is LUS4023.
- Paths meet only at a `match` the program writes: a token left unused at
  the end of a block is the usage error of section 2.7 (LUS4001).
- An access left with different contents ends with the `match` of the
  scrutinee over them, where the scrutinee is a variable, and otherwise
  with an erased field of the value of the branch; where every branch left
  it full, it is `.Initialized` of that. The `Host`, whatever the
  scrutinee, keeps what each branch did in an erased field of its value,
  which may name what only the branch has; its trace after the `match` is
  `append(did, done)` (section 4.2).
- A local the branches rebind has the value they agree on, or the `match`
  over them, and the type the first falling-through branch leaves (others
  differ: LUS2001).
- A content or a type that names what only a branch has does not leave it:
  "give it in the value of the branch" (LUS4023).
- A branch that ends in a `loop` owes what the loop owes first (section
  2.14), then what it leaves, at each exit; so do the branches after `else`
  of a binding with exits.

**Patterns.** A pattern takes its form from the class of the constructor's
type at its declaration, as a call does (section 2.3):

- Not `ghost`: a named field is `name = pattern` or the bare `name`; an
  implicit field is left out or `name = pattern` after the named ones; a
  `tracked` field is left out (into scope with no name) or
  `name = pattern`. `(name)` alone binds the field of that name, whatever
  its class. `name = _` leaves the field out. An entry that names no field
  is LUS2009, and a name one pattern binds twice is LUS1007.
- `ghost`: positional fields, `_` discards; implicit ones as above.
- A field left out stays in the value, reached by path (2.10); if the
  scrutinee is not a name, a `linear` field left out is a usage error.
- A pattern with every entry left out is bare, `.Yes`.

An erased field left out whose type has a goal form of 3.1 is a hypothesis
with no name; a `Frozen`, `Invariant`, `Permanent` or `Exposed` left out is
a candidate of the search (section 4.6).

A constructor in a pattern is `.name` (no look-through, section 2.3). A bare
name is a variable. A variable or `_` as a whole branch is a catch-all; it
refines nothing, and `_` needs the scrutinee held at `ghost` or `free`.

**Rows.** Branches are rows tried in order. Patterns nest, and `p | q`
binds the same names at the same types in both (LUS2056). The core sees one
level: the checker writes a tree that tests, at each step, the first place
in reading order where the first possible row has a constructor. A value no
row takes is LUS2014, and the error writes it as a pattern. A row reached on
two paths has one body, checked once with its names as variables, whose
type names nothing a path has of its own (LUS2056); on each path it has, as
a hypothesis, that the scrutinee is none of the earlier rows made only of
constructors, where that path proves it.

**A `match` on a quotient.** A value of `Quotient(T, Related)` has one
branch, `.Class(value = x)`, which owes that related values give one value:
`function (a: T, b: T, related: Related(a, b)) -> Equal(R, branch(a),
branch(b))`; where `R` depends on the class,
`Equal(R(.Class(b)), cast(R(.Class(a)), R(.Class(b)), ap(R, .Class(a), .Class(b), .Step(related)), branch(a)), branch(b))`.
Where `R` is a proposition it
owes nothing. The proof is a local of that type in scope, or else a hole
(section 3); it is erased.

**`as`.** `pattern as name` names, refined, the whole value the pattern to
its left takes apart; it nests and works in bindings. Using the name is one
use of every field (section 2.10), so a field used once cannot also be used
on its own.

### 2.7 Blocks

`{ stmt* [expr] }` is a block. A last expression without `;` is its value,
with its type; a block that ends with `;` or a binding, or is empty, has
none. A last expression that has no value itself (a `match` or `loop` whose
branches have none, a call of a function without `->`) needs no `;`. A
`match` used as a value has a value in every branch, and they agree; a
`match` with no branches agrees with both uses. A block with no value where
a `T` is expected is LUS2012 (drop the `;`, or add one), except at a tuple
type of class `tracked`, whose fields are found there (section 2.5). A block
with a value where none is expected is LUS2027 (add a `;`, or `-> T`).

`{ x = e; rest }` binds `x` for the rest of the block. Evaluation is in
textual order, the only sequencing construct. The binding is transparent:
the checker may unfold it. The exception is a value that is, or runs at any
depth, a call that is no term: its name is then a new value, known only by
the call's result type (rule 6 of 1.3). A binding is not recursive and only
creates: `x = e;` with `x` a local or parameter in scope is LUS2032, "`x`
already exists: write `mutable x = e`". A local may hide a top-level name.

**Writes.** `mutable path = e;` is the only write. Through an address, or on
a local with an address, it writes a cell and asks its whole access (section
2.10). On any other local it rebinds the name for the rest of the block. A
top-level definition is never written (LUS2040); a cell of static memory is
written through its address. A write in a `match` branch reaches the
enclosing block (section 2.6); one in a `loop` is section 2.14.

A write in an erased position (the value of a binding written `ghost`, an
argument for a `ghost` binder or a type) changes nothing after it, since
nothing there runs: a write there to a local bound outside it is LUS4030.

**Bindings.** `name: T = e;` declares a type; a mark at the head of `T` is
the binder's (section 1.2). The value runs once and is counted once, at the
class of the binder; a variable or path given as the value flows into the
binder by the tables of 1.1, so `y: u64 = z` with `z: linear u64` uses `z`
as `plus(z, z)` does. A binding written `ghost` whose value is a call that
is no term is LUS4021; without `ghost`, such a call runs whatever the class
of its result. A binding written `ghost` whose value may not end still runs
(section 2.8), and a value used once it returns is dropped (LUS4001).

A statement `e;` discards its value: a `linear` value is a usage error, a
`free` or `ghost` one is dropped, and an erased one whose type has a goal
form of 3.1 stays in scope as a hypothesis with no name. A call used as a statement, or bound by a
pattern that leaves them out, puts each `tracked` field and each fact of its
result in scope with no name: a fact with a goal form of 3.1 is a
hypothesis, and a `Frozen`, `Invariant`, `Permanent` or `Exposed` is a
candidate of the search (section 4.6). A token with no name is found as a
named one is (section 4.6).

**A call that is no term** inside an expression is bound in front of its
statement, left to right, under a name the program cannot write (as an
operator is, section 2.12). Its requests are answered where it stands and
asked for the last time right after it (section 4.6). So an action may be an
argument, the head of a path or a scrutinee. That name, and the name of what
a call used as a statement leaves with no name, is the call as written: its
tokens without comments, one space where the source has any, none after
`(` or `[` or before `)`, `]` or `,`, and no `,` before a closing bracket.

A block, `match` or `loop` inside an expression that changes an outside
local, uses an outside token, or gives a new value is bound in front of its
statement in the same way, in the order the statement runs: the parts of the
statement written before it are bound before it, and read what was there
before it ran. `y: u64 = x + { mutable x = a; x };` adds the old `x` to `a`.

`constant` is section 2.15.

**Patterns in a binding.** `pattern = e; rest` is
`match e { pattern { rest } }`, accepted when exactly one constructor can
unify with the type of `e`. `pattern = e else { branch* }; rest` is
`match e { pattern { rest } branch* }`: the branches after `else` cover the
other constructors, and each is a value of the enclosing block. Everything
of section 2.6 holds of both.

**The end of a block.** A token in scope at `}` leaves as a token of the
outside scope or in the value of the block, as from a branch (section 2.6);
a token whose type names nothing, a `Heap`, leaves as it is. A local with an
address ends there (section 2.10). A value used once with nowhere to go is
LUS4001: an `Allocation` left there is a leak.

### 2.8 Termination

Code ends unless a `loop` says `unbounded` (section 2.14). The core accepts
one kind of recursion: structural recursion on an inductive argument.

**Structural.** A function recurses on a list of its parameters: every
recursive call passes, at the first place of the list where its argument is
not the parameter itself, a piece of that parameter. A **piece** is a
variable a pattern bound while taking the parameter, or a piece of it, apart
(in a `match`, a binding or a path), a binding of a piece, or a piece of
function type applied to any arguments (`fuel.below(less)`). A value that
went into a tuple, a constructor or a call and came back is not a piece. In
a cycle of forward declarations each function has its own list, and every
call in the cycle passes the caller's parameters at the callee's list up to
one place, where it passes a piece. Such lists exist, or the recursion is
LUS5001. Every occurrence of `self`, a label, or a forward-declared name in
its own cycle must be such a call: the name is not a value there. LUS5001
says to write a `fuel` or a `loop`. The core keeps the function as written.

**Fuel.** Recursion on a measure is built in the prelude.
`Accessible(less, x)` is the accessibility predicate of an order `less` over
any type: one constructor, whose field gives `Accessible(less, y)` for every
`y` below `x`, and only `ghost` fields, so code that runs may take it apart
(rule 5 of 1.3) and nothing of it remains at runtime. A function that takes
`fuel: Accessible(NaturalLess, m)` and calls itself with
`fuel.below(less)` recurses structurally on `fuel`.
`every_natural_is_accessible` proves it at every `Natural`, taking the
number apart and never the proof, so a fuel from a closed number computes.
`lexicographic_pairs_are_accessible` gives a fuel over pairs of two
measures, the first counting more; a call owes `Lexicographic` ("`a` goes
down, or `a` stays and `b` goes down"), which a hole decides as
`.LexicographicFirst(_)` or `.LexicographicSecond(_, _)`, and its two
`Objective` facts are holes decided at `Natural` (section 3.8). More
measures nest.

A written fuel is a parameter with a default, so a caller leaves it out and
gets `every_natural_is_accessible()`, and is part of the function's type; a
fuel the checker infers (section 2.14) is not. The checker does not unfold
such a function past taking an unknown fuel apart.

```
log2 = function (n: u64, fuel: Accessible(NaturalLess, n) = every_natural_is_accessible()) -> u64 {
    ... self(n = n / 2, fuel = fuel.below(smaller)) ...
};
```

**May not end.** A definition **may not end** when it has an `unbounded`
loop or mentions a definition that may not end; a mention is enough, a call
is not needed. The checker works it out. Such a definition runs and code
that runs calls it freely, but it is opaque to the checker: never unfolded,
never erased, never in a type, never a proof, and a `constant` that reaches
it is stuck (section 2.15). A mention of it, or an `unbounded` loop, in an
erased position or in a tracked function is LUS5003, which names the loop.
A binding whose value may not end runs where it is written, whatever its
class: `never: Empty = loop () unbounded { self() };` proves nothing to the
lines after it, which are never reached.

**In a record.** A name held in a field of a constructor or a tuple runs
nothing (rule 6 of 1.3): a record that holds what may not end ends itself,
and may be a key. What may not end is followed through the values that hold
it: a definition's value and a function's result hold what their bodies
write in their fields, at any depth and over all branches, and what a call
they give back holds.

- Where code has to end (an erased position, a `constant`), such a record
  stands as an argument of a type former and as the base of a projection
  of a field that ends. A projection of a field that may not end, or the
  record anywhere else, is a mention (LUS5003). So with
  `make = function (x: u64) -> Ops { .Ops(forge = forge) }`,
  `make(x).size` stands there and `make(x).forge` does not.
- Where it runs, a call through such a field is a call of what may not end.
- A field declared of a function type that runs and takes or gives a value
  used once counts for none of this: a call through it is no term and never
  stands where code has to end. The type is read as the constructor
  declares it, so a field of a parameter type `G` is never such a field.
  A projection of it is still a mention of what it holds. A definition
  that runs and mentions the record may call such a field, so there the
  mention counts every field; one that is erased or tracked counts it as
  an erased position does.

### 2.9 Modules and visibility

A file is a module. `public` exports a name. `public` on a type exports the
type, opaque outside (no construction, no `match`); `public` on a
constructor exports that constructor. A value that holds tokens is opened,
and a `tracked` value of one constructor is opened or built by the search,
only where its constructor is visible: elsewhere the request is LUS4022
(section 4.6), and a client calls a function of the module.

**Roots and paths.** Each root given to the compiler is a named directory,
`lus check --root std=library --root app=src src/main.lus`. Root names and the
names of the prelude form a scope outside every file, which a definition or
local of the file hides. A path from a root is `root.folder.file`, folders
then a file `name.lus`; a path that ends in a folder or names a missing file
is LUS1002, with the directory looked in. A file belongs to the root whose
directory contains it, the deepest if several; a file under no root is
checked but cannot be reached. A root that is not a directory, two roots
with one name, one directory under two names, and a name under a root that
is both a file and a folder are LUS1013.

`std.prelude` and `std.fixed_integers` are always in scope: their `public`
names are bare in every file, below the file's own names. The checker knows
`Natural`, `Equal` and `Accessible` by name, and the operators are sugar
for `std.fixed_integers`. A name of the file, or one a pattern on a module
binds, hides a name of the prelude. A root name that is also a prelude name
is the root at the head of a path and the prelude's name elsewhere.

A name no scope binds is LUS1004, with up to three close names. `self`
outside a `function` or a `loop`, and `Self` outside a `type`, are unknown
there. So is a name of the library that a form of the language stands for,
where the run does not have it, and the error names the form: the external
of an operator and the fuel of a recursion (the prelude and
`fixed_integers.lus`), `Pointer` of `memory.lus` for `.pointer` and a write
through an index, `List` of the prelude for a list or array literal, and
`cast` of the prelude for a token found by a proof of its argument (section
4.6).

**A module is a value.** A path that ends in a file is a value whose fields
are the `public` names of the file: `std.array_list.push`, or
`array_list.push` after `array_list = std.array_list;`. In the theory it is
the telescope of its `public` names in dependency order: a type, an erased
or a tracked function is a `ghost` field, a function that runs a `free` one,
and a field path on it reduces to the field. A module has no type that can
be written, so it stands only where none is asked: the right side of a
definition or a pattern binding, and the head of a path; elsewhere LUS1010,
"a module has no type: bind it, or reach a field". A root or a folder is
only the head of a path.

A definition that binds a module, or a field of one, is a definition like
any other, in a file or a block, and `public` exports it. A `public`
definition whose value is a field of another module is a re-export: the
type stays that module's, opaque where it is opaque, and errors print it
with that module.

**A pattern on a module.** A tuple pattern takes fields of a module by name,
in any order: `(Pointer, Access, allocate) = std.memory;`,
`(freeze = pin, leak) = std.memory;`. `name = other` binds `name` as
`other`. Fields not listed are not bound, which drops nothing. A name that
is not a field is LUS2011, with the closest field; one that is not `public`
is LUS1005. At the top level, `public` before an entry exports the name the
file binds, and a tuple pattern whose value is no module is LUS0005: "bind a
module, or take the value apart inside a body".

**The graph.** A path whose head resolves to a root is an edge from the file
to the file it ends in. A file that writes a step of section 2.10 (an index,
`.pointer`, `.dereference`, a string literal, a write to a path) also has an
edge to `std.memory`, which those steps call, without bringing its names
into scope. A module is loaded when first reached; one reached while still
loading is a cycle, LUS1003, which lists the modules along it.

**Seeing and naming.** The checker sees every module in the graph. A value
whose type comes from a module the file does not reach is held, passed and
returned as any other; naming the type needs a path. A type is identified by
the file that defines it and its name. Errors print a definition with its
module, `bx.Secret`.

A constructor written `.name` needs nothing in scope; `Type.name` needs the
type in scope (section 2.3) and the constructor exported by its module
(LUS1005, naming that module).

**Names.** A name is whole words: `square_root`, never `sqrt`. The library
follows these patterns, which the checker does not enforce: an operation is
a noun shared by every number and trait (`sum`, `remainder`), prefixed by
the number only where no trait holds it (`natural_minimum`); what decides
is `decide`, followed by what it decides; propositions, types and
type-valued fields are capitalised (`LessOrEqual`); a binder holding an
instance is named by its role or by its trait in lower case
(`addition: Addition(T)`), or by a capital where it fixes types (`A`); an
instance is `of_` and the other side (`point.of_decidable_order`); a lemma
is a short sentence of what it states, of at most seven words, with `is`,
`gives`, `below` and `at_most` (`length_of_append_is_sum_of_lengths`); a
name from outside, such as a C symbol, stays as it is.

### 2.10 Cells and paths

**Addresses.** An address is a value of type `Pointer(T)`, a former of
`memory.lus` that the checker and the backend know:

```
public external Pointer: function (T: Type) -> free Type;
```

It is one word, of class `free` whatever `T` is. A `type` with erased value
parameters is written there without them, `Pointer(ArrayList(T = u64))`
(section 2.3); a declared former keeps its arguments. A `Pointer` gives no
right: a read or a write asks an access to its cell (below). It is an
allocation, which never shows in the source, and an offset; two addresses of
two allocations are never equal. There is no `+` on a `Pointer`: an address
inside an allocation is made only by `.pointer`, field and index steps and
`slice`.

With `a` the number of a `Pointer(T)`, `0 < a` and `a + size(T) < 2^64`, of
every `Pointer`, with or without an access, and nothing tests it at run
time. So `Option(Pointer(T))` is one word, `.None` the zero (section 5). It
holds because each way of making a `Pointer` keeps it: an allocation never
holds zero nor ends at `2^64` (an `external` that gives a `Pointer` assumes
it); a field lies inside its record; `index` and `slice` owe their bounds;
`retype` owes that the new cell is no larger; a cast needs equal types; a
view at the parameters an access states keeps the number; a read gives a
`Pointer` made before; `from_exposed` gives the address of an access;
`Valid` at a `Pointer` owes the bound (section 3.5); `with_address` owes it.
`pack`, `unpack` and `to_bytes` make no `Pointer`. `at_cell` and `at_offset`
name an address at any number, but they are erased, so no `Pointer` that
runs comes from them.

**A cell and its content.** A **cell** is a place in memory that holds a
`T`: an allocation (section 4.2), a local with an address (below), static
memory (section 2.2), and each field or element of a record or array in a
cell. Its **content** is a value of `Content(T)` of the prelude:

```
public Content = ghost type (T: Type) { public Uninitialized, public Initialized(value: T) };
```

A `T` where a `Content(T)` is expected is its `.Initialized`, and so is a
constructor of `T` or a call whose type only that place fixes, taken at
`T`; the printer shows `v` for `.Initialized(v)`. `.Uninitialized` stands in types, in
`[.Uninitialized; n]` and for a field written into a cell (below), never as
a value in the program. A content is **full** when it is `.Initialized(v)`
and no array in `v`, at any depth, has a cell that is not full; `Full` of
the prelude says so and the checker decides it (section 3.1).

**`Access`.** The right to use a cell is a token:

```
public external Access: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1) -> tracked Type;
```

`Access(at, content, part = p)` says what the cell holds and which part of
the right it is; part 1 is the **whole** access. A call never names an
access: the checker finds it by its address (section 4.6).

| Use | Asks | Leaves |
|---|---|---|
| a read at a type of class `free` | any part, and a full content | the access as it was |
| a read at a type of class `linear` | part 1, and a full content | the content `.Uninitialized` |
| a write | part 1, and a content `.Uninitialized` or of class `free` | the content written |
| the end of the cell | part 1, and a content `.Uninitialized` or of class `free` | nothing |

A cell ends at the `}` of its local or at a `deallocate` (section 4.2).
Reading a content that is not full is LUS4005; overwriting or ending a full
content of class `linear` is LUS4006; no access in scope is LUS4018; less
than part 1 where part 1 is asked is LUS4019.

A read and a write are calls of `memory.lus`, each one load or one store:

```
public external read: function (
    T: free Type = _,
    at: Pointer(T),
    content: Content(T) = _,
    part: Part = _,
    full: Full(content) = _,
    access: Access(at, content, part = part) = _,
) -> (got: T, same: .Initialized(got) == content, access);

public external move_out: function (
    T: linear Type = _,
    at: Pointer(T),
    content: Content(T) = _,
    full: Full(content) = _,
    access: Access(at, content) = _,
) -> (got: T, same: .Initialized(got) == content, access: Access(at, .Uninitialized));

public external write: function (T: linear Type = _, at: Pointer(T), access: Access(at, .Uninitialized) = _, value: T)
    -> (access: Access(at, value));
```

A read at a `free` type is `read`, at any other `move_out`; a write over a
content of class `free` forgets it first (below). `part` of `read` is fixed
only by the access found, so a read takes all that is held and gives it
back. Each takes the access, so
is no term, bound in front of its statement (section 2.7). The equation
`same` is taken apart where the value is bound, so the value read is the
content, by conversion: reading is knowing. A type speaks of what a cell
holds only through the content of its access.

A cell has the one type of its `Pointer(T)`. A cell of a some-type
(section 2.3) takes any value of it, and the access says which.

**Forgetting.** Where `.Uninitialized` is asked and the content held is of
class `free`, the checker empties it first: a change of the content, not an
equation. It goes cell by cell: a record field by field (a field used once
must have been moved out), an array cell by cell, or whole where its cells
are not known one by one.

**Paths.** A path is a variable followed by steps: `x.f`, a field; `x[i]`,
an element of an `Array(T, n)`; `x.dereference`, the cell an address points
to. A **place** is a variable held at `linear` or `free`, a field or element
of a place, or a `.dereference`. `.pointer` gives the address of a place,
comes last, and touches no access; on what is no place it is LUS2038 ("keep
the value in a variable first"), and so is an index step, which reaches its
element through the address of the array.

- A field or index step goes through any number of `Pointer`s, reading each
  one held in memory: `vector.buffer[i]` reads the field `buffer`, then
  names its element `i`. `p.dereference.x` is `p.x`.
- `.dereference` names the whole cell; on what is not a `Pointer` it is
  LUS2011. A `Pointer` where a `T` is expected is a type error, never a
  coercion.
- `x[i]` and `x[i].pointer` owe `NaturalLess(natural(i), n)` (3.1).
- In an erased position a path goes through no `Pointer`, and `x[i]` reads
  nothing (LUS2011): a content is named through its access (`held.count`,
  `content_at`). There an address path stands as a term, and
  `x[i].pointer` is `at_cell(x.pointer, natural(i))`.

A path that ends in a cell is read where a value is expected and written by
`mutable path = e;`.

**A local with an address.** A local whose `.pointer` is taken anywhere in
its scope, or whose type holds an `Array` that is not behind a `Pointer` nor
in a `ghost` or `tracked` field, is a cell in the frame:

- Where it is bound, the cell is made and written, and its whole access and
  its **frame mark**, a token `Frame(at)`, come into scope with no name.
  Only the end of the cell takes the mark.
- A read by name reads through the access, and `mutable x = e;` writes
  through it, by the rules of a cell.
- `x.pointer` is a `Pointer` of its type with the positional value
  parameters of a `type` left out, but one its layout reads (section 5).
- In an erased position `x` is the content of its access (rule 1 of 1.3).
- The cell ends at the `}` of its scope, before the value of the block is
  given or a tail call is made (section 2.14), and its whole access must be
  there (LUS4019) with a content its end accepts (LUS4006). So an address
  may leave, but an access to it cannot: it is LUS4018.

Any other local has no address; `mutable x = e;` rebinds it, and `x` takes
the type of the new value, which must equal its type up to erased value
parameters (LUS4016).

**Records.** For a type with one constructor and for a tuple, `v.field`
names a field, at any depth, where the constructor is visible (section 2.9).
A quotient has no path (section 2.6); a value of several constructors is
taken apart by a binding or a `match`. On a some-type a path goes through to
the value, and names a parameter left out by its name. The type of a field
stands under the parameters and the fields before it, and never reads an
index, so a path gives no equation of an index: a binding or a `match` does.

A record is its fields:

- `v.field` uses that path only; `v` alone uses every field. A `free` or
  `ghost` field is read any number of times; one used once is moved out
  once. Every `linear` or `tracked` path is used exactly once, and branches
  agree path by path.
- Where a branch makes the type of `v` a record (a `match` on the
  scrutinee), its paths are counted in that branch; outside it `v` counts
  whole.
- `mutable v.field = e;` writes that path only. A use of `v` as a whole is
  the constructor applied to its fields as they are then, checked in one
  go, so dependent fields are replaced one after the other and the error,
  if any, is at the whole use.

In the core this is projection: the field of a tuple, of a constructor
application, or, under a cast, the field cast along it (section 1.5); it is
stuck on anything else. Eta holds for one constructor and no index. A
lambda that mentions `v.count` in a type captures that field, not `v`. A
path is not a pattern: a result for a path is bound first, then written.

**A record in a cell.** A record in a cell is its fields in cells: `p.f` is
the cell at the address of `p` plus the offset of `f`, and `p.f.pointer` its
address. An erased or `tracked` field has no cell: a path to it is a
projection of the content, never a load.

An access to a record whose constructor is visible is **cut** into an
access per field in the program, at the same part, and a **shell**; it is
**mended** from them. The checker does both where a field or the whole is
asked (section 4.6), so a field is read or written while the others stand.

**The cells of the fields.** A field **mentions** a field, or a parameter
of its type left out, that occurs in its type after evaluation with
definitions folded, directly or through a field it mentions. The cell of a
field that mentions others has its type with those left out, a some-type
(section 2.3) whose erased fields are, in order, the parameters left out,
the fields mentioned, and the field itself as `self`. So the cell of
`buffer: Pointer(Array(T, natural(capacity)))` in an `ArrayList` takes a
buffer of any capacity, and the mend checks the fields against each other.
The cut of a cell of a some-type goes through to the fields of its `self`.

**Views.** A field whose type mentions erased fields only is at the values
the access to the record, or the shell its cut left, states:
`Access(at, .Initialized(v))` gives the field's address and cell its type at
`v`'s values, and the shell keeps those values until the mend. The value of
a some-type is such a field, at the address of the cell. A view is valid
while an access states it: each use asks an access at its type, and once the
cells are mended into an empty cell at the some-type, a use of the viewed
address is LUS4018. A view costs nothing: the layout is the same at every
value of erased parameters (section 5).

Two moves of the checker, which run nothing, take a cell of a some-type `S`
at its full type `F(p)` and back, at the same part:

- An empty cell, at any `p`: `Access(at, .Uninitialized, T = S)` is
  `Access(at, .Uninitialized, T = F(p))`. Where `Pointer(F(p))` is asked of
  an empty cell of `S`, it is taken at `F(p)` and its address viewed there.
  A cell whose access was cut is not taken.
- A full cell, at the parameters its content packs only:
  `Access(at, .Initialized(packed), T = S)`, with `packed` holding `p` then
  `value`, is `Access(at, .Initialized(value), T = F(p))`.

In an erased position, the address of a cell of a some-type is an address of
the full type at whatever values the type it stands in names; an address
grants nothing, and only a move or a view makes a token at it.

**The shell.** `Shell(at, content, part, taken, kept)`, a `tracked` token
of `memory.lus`, is what remains of the access to the record when its fields
are taken: its erased fields and padding. `content` is the content at the
cut. `taken` lists, in order of declaration, the `tracked` fields that came
out whose type is not all there is of them (below), as a `List(Piece)` of
erased `.Piece(T, token)`, `.Nil` by default. `kept` is `.None` by default,
or `.Some(n)` where a write started constructor `n` (from 0) in an empty
cell (below). Only the cut and the start make a shell, only the mend takes
one, and all three are built in.

**The cut.** It gives each field in order of declaration, then the shell. A
token that comes out of a cut is new: no shell names a token another cut
gave or the program made. What a cut gives is bound before it is taken
apart (section 2.7). A `tracked` field of the content comes out at the cut:
as itself at part 1; below it, only one of the tokens that have a part
(`Access`, `Allocation`, `Device`, `Stake`, `Seen`) or an allocator's
`A.Owned(instance, at, part)` (section 4.7), at its part scaled by
`part_product(outer, inner)`. A content that holds another token is not cut
below 1 (LUS4019, "the content holds a `Prophecy`"); `Splits` says which
types split (section 3.7). An empty access is cut into empty accesses and no
token, so a record is built in its cell field by field. Where the
constructor is not visible there is no cut (LUS4022).

**The mend** takes the shell, the access to each field and the `tracked`
fields that came out. A token answers for a `tracked` field by conversion,
then by 3.2 (section 4.6), and holds what the shell's content has there only
if it is **the one the shell names** (its place in `taken`), or if its
**type is all there is of it**: `Access`, `Allocation`, `Shell`, `Stake`,
`Open` of `system.lus`, or a tuple of these, but not a type a later instance
fills in, as `A.Owned`. Any other token holds what it is. The search offers
the named token first. There are two mends:

1. Where each field holds what the content of the shell has, the mend gives
   that content back, at any part, and owes nothing more.
2. Otherwise it asks part 1 (LUS4019) and is a use of the whole: below
   part 1 a shared record is never changed, and a `tracked` field must be
   the one the shell names ("the shell of `p` gave out another `Answer` at
   `answer`"). It gives the content asked, compared field by field by
   conversion and then 3.2, or, if none is asked, the constructor applied
   to the fields as they are, with each `tracked` field that is the named
   token read from the shell's content. An erased field whose type has not
   changed is the shell's where nothing else fixes it or it is a
   proposition of the constructor; any other is found or decided at the new
   content (section 2.3). The mend is checked in one go.

A known content asked says which mend is tried; otherwise the first is. A
content `.Initialized(v)` with an unknown in `v` is not known. When it is
the constructor written out with an unknown, the whole is asked, every field
is in the program and the first mend fails, the mend waits for the
statement that asks it, which fixes the erased fields the mend leaves open;
a mend at the end of a scope does not wait.

**An index.** A record whose one constructor refines an index is cut and
mended as any other. A content that is a variable nothing took apart is
taken apart by a pattern binding where unification defines it (section
2.6), so the cells hold its variables and the binding gives the index
equation; elsewhere the cut projects. The second mend builds the
constructor at the index its fields fix. An index the cell's type leaves out
is that one; any other that does not convert with the cell's is an equation
the mend owes, decided by 3.1 and 3.2 where the whole is asked, and the
content is cast along it (sections 1.5, 3.4); its failure is "`p` is asked
whole, and its constructor fixes another index than its cell has". Where
the fields are those of the shell's content, the checker proves it by
cases, a `match` of one case on that value.

```
Header = type { Header(length: u64, kind: u64) };

// header: Pointer(Header), with Access(header, .Uninitialized) in scope
mutable header.length = 0;             // cut: the cell of `length` is written, the shell stays in scope
mutable header.kind = 3;               // mended where asked: Access(header, .Header(length = 0, kind = 3))
```

A token inside a content is used by following its path: in `get` of
`array_list.lus`, `vector.buffer[index]` reads `buffer` through the access
`read`, and the element through `held.buffer_access`, which comes out at the
cut and goes back at the mend. A read of the whole moves the record out and
puts its tokens in scope; a write of the whole finds them back.

**A variant in a cell.** A value of a `type` of several constructors, none
refining an index, is a **variant**. In a cell it is its tag and the fields
of one constructor, at the offsets of section 5.

- Where the access in scope at `p` states `.C` (in the branch `.C` of a
  `match` on `p`, after a write of `.C(...)`, or by the hypothesis of the
  branch along which the access is cast), the cell is the record of `.C`,
  cut and mended as a record with a shell that keeps the tag and the erased
  fields of `.C`. The mend gives `.C` and no other (LUS3002), or at part 1
  `.Uninitialized` where every field in the program is.
- `p.f.pointer` names field `f` of `.C` whatever the cell holds. Where no
  token at `p` states a constructor, `p.f` is at the constructor of the
  innermost branch around it of a `match` on a value of the cell's type.
  Fields of two constructors may share an offset, and no law relates their
  addresses. A field path where no constructor is stated either way is
  LUS2011, "`p` holds a `Seat`, of several constructors: `match p` to reach
  a field"; a read or write needs an access cut at `.C` (LUS4018).
- The tag is read by a `match` on the address and written by a write of the
  whole cell, `mutable p.dereference = .D(...);`, which asks the whole
  access emptied or forgettable: a field moved out or lent keeps the tag
  from being written (LUS4006, LUS4018).
- In that write a field may be `.Uninitialized` at any depth. The write
  **starts** `.D`: it stores the tag where the layout has one (nothing at
the niche shape or for a record), and leaves
  the cell cut at `.D`, with a shell that keeps `.D` and an empty access per
  field. Fields given values are written in order; the program fills the
  rest in place, and the cell is mended where the whole is asked: `.D` of
  what the cells hold, or `.Uninitialized` if all are empty; an empty cell
  beside a full one is LUS4005. A record and a local
  (`m: Message = .Page(bytes = .Uninitialized);`) are started the same way.
  An erased or `tracked` field is not written there, and a field that is an
  array is given whole (LUS4002).
- A `match` on the address reads the tag through `Shell(p, .Initialized(v))`,
  at any part, where no access at `p` is in scope and the known layout has
  the tag shape (tag bytes at offset 0 that no field covers) or no tag. With
  the niche shape, an unknown layout, or a shell whose content is not
  `.Initialized(v)`, it is LUS4018: "the shell `shell` holds no byte of the
  tag: `Slot` keeps its tag in a field; add `#[tagged(u8)]` to `Slot`"
  (section 2.2).

**Arrays.** `Array(T, n)` is `n` values of `T` at consecutive addresses, a
former of the prelude the checker and the backend know:

```
public external Array: function (T: linear Type, n: Natural) -> linear Type;
```

It has the class of `T`, and `Array(T, 0)` is `free`. As a local, a field or
a tuple entry, `n` is a closed term (LUS6002, section 5); behind a `Pointer`
it may be anything. A local array is a local with an address. Two array
types are equal when 3.1 decides their lengths equal (section 3.4). Its
values are `[e; n]` and `[a, b, c]` (section 2.11).

Held at `ghost`, in an erased position, an `Array(T, n)` is the list of the
contents of its cells, a `List(Content(T))` of length `n`, which
`array_length` states in every file:

```
public external array_length: function (T: linear Type = _, n: Natural = _, a: ghost Array(T, n)) -> length(a) == n;
```

The content of a cell of `Array(T, n)` is `.Initialized` of that list, or
`.Uninitialized`, which the checker takes as `[.Uninitialized; n]` and back
with the whole access only. A `List(T)` where a `List(Content(T))` is
expected is `contents(items)`, the list of its full cells, and unification
goes under `contents`.

Held at `linear` or `free`, it is `n` values the program has **in hand**, no
cell empty. A value in hand is a name held in the program and its fields in
the program; the result of a call that is no term; a call that is a term of
a callee that runs (in hand or a global name), whose result is held in the
program and whose arguments for binders in the program are in hand or
integers; a tuple or constructor whose fields in the program are in hand,
integers or functions; a name bound to one of these; a key (section 2.15);
and a local of a hole, as it was at the site. A name held at `ghost`, a call
of a `ghost` function, `absurd` and `cast` are not in hand. A type names a
value in hand by its name, which stands for the list of its cells, all
full, so it is `Filled` (section 3.1) and its bytes are full (section 3.5).
A literal named in a type is that list, `contents([a, b, c])` or
`[.Initialized(e); n]`, and so at every depth of a value written out. A
top-level constant is named by its name, unfolded only where a step needs
what it holds; a key is named by its name and not unfolded. A cell behind an
address is never in hand.

**The length of a content.** A binder for the content of an array is an
erased array, `cells: ghost Array(T, n)`, never a bare `List(Content(T))`.
A list given there owes that its length is `n`: the checker pairs it with a
proof of `Equal(length(list), n)`, erased and never written, which the
kernel checks as any decided proof. A term of type `Array(T, n)`, or a list
whose length is `n` by computation, needs none. Otherwise the length is a
goal of 3.1 (section 3.1, "Contents"), read off the form of the list by the
prelude's lemmas: `.Nil`, `.Prepend`, `[e; k]`, `append`, `take`, `drop`,
`update`, `contents`, and a term of type `Array(T, m)`; any other list is an
atom, whose length a fact in scope gives (LUS3001 where none does). In a
type, the facts in scope are the binders before it.

**At an index.** Reads and writes at an index are three more functions of
`memory.lus`, each its function above taking the access to the array,
owing `inside`, and leaving `update` in the content:

```
public external read_at: function (T: free Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _,
                              part: Part = _, i: u64, inside: i < n = _,
                              full: Full(content_at(cells, i)) = _, access: Access(at, cells, part = part))
    -> (got: T, same: .Initialized(got) == content_at(cells, i), access);

public external move_out_at: function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n) = _,
                                  i: u64, inside: i < n,
                                  full: Full(content_at(cells, i)), access: Access(at, cells))
    -> (got: T, same: .Initialized(got) == content_at(cells, i),
        access: Access(at, update(cells, i, .Uninitialized)));

public external write_at: function (
    T: linear Type = _,
    n: Natural = _,
    at: Pointer(Array(T, n)),
    cells: ghost Array(T, n) = _,
    i: u64,
    inside: i < n = _,
    empty: content_at(cells, i) == .Uninitialized = _,
    access: Access(at, cells) = _,
    value: T,
) -> (access: Access(at, update(cells, i, value)));
```

A write at an index over a content of class `free` forgets the cell first;
the two updates are one by `second_update_overwrites_first`.

Addresses inside an array are named by two erased functions and made by two
that run, all terms. `at_cell` is a range of one cell retyped to its element,
with `element_fits_in_array_of_one(T)` its proof:

```
public external at_offset: ghost function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), from: Natural, count: Natural = _)
    -> Pointer(Array(T, count));
public at_cell = ghost function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: Natural) -> Pointer(T) {
    retype(U = T, at = at_offset(at, i), fits = element_fits_in_array_of_one(T))
};

public external index: function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: u64, inside: i < n = _)
    -> (cell: Pointer(T), same: Equal(cell, at_cell(at, i)));

public external slice: function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), from: u64, count: u64,
                            fits: from + count <= n = _)
    -> (piece: Pointer(Array(T, count)), same: Equal(piece, at_offset(at, from)));
```

`x[i].pointer` is `index(at = x.pointer, i).cell`. The laws of addresses,
erased equations with no condition, are `offset_of_offset`
(`at_offset(at_offset(at, i, count = m), j, count = k)` is
`at_offset(at, natural_sum(i, j), count = k)`) and `offset_whole`
(`at_offset(at, 0, count = n)` is `at`), declared, and
`cell_of_offset_range_is_shifted_cell`, proved; the checker states them
where it cuts, and 3.2 reads them. `address_offset` gives the number of a
range, `address(at) + i * size(T)`, under `within: i + k <= n`; only a
program calls it.

An access to an array is cut, where a range or a cell is asked (section
4.6), into the accesses to two ranges, and one cell is an access at
`at_cell(at, i)`. The content of a piece is spelled one way, with `cells`
the content of the array:

| Piece | Its content |
|---|---|
| the first `k` cells | `take(k, cells)` |
| the cells from `k` on | `drop(k, cells)` |
| `count` cells from `from` | `take(count, drop(from, cells))` |
| the cell at `i` | `content_at(cells, i)` |

| Mended | The content of the array |
|---|---|
| as cut | `cells` |
| the cell at `i` changed to `c` | `update(cells, i, c)` |
| and the cell `m` after `i` changed to `d` | `update(update(cells, i, c), natural_sum(.Successor(i), m), d)` |
| `count` cells from `from` changed to `r` | `append(take(from, cells), append(r, drop(natural_sum(from, count), cells)))` |

The prelude proves each equation, and the access is cast along the equation
of the two arrays, which `equal_contents_give_equal_arrays` gives from that
of the lists:

```
public equal_contents_give_equal_arrays = function (
    T: Type = _,
    n: Natural = _,
    a: ghost Array(T, n) = _,
    b: ghost Array(T, n) = _,
    same: Equal(a, b, T = List(Content(T))),
) -> a == b { .. };
```

**Layout.** `layout(T)` of the prelude is the layout of section 5 as data:

```
public Scalar = ghost type { public Number(signed: Bool), public Byte, public Address, public Code };
public Layout = ghost type {
    public Scalar(kind: Scalar, size: Natural, align: Natural),
    public Array(element: Self, count: Natural),
    public Unaligned(inner: Self),
    public Record(fields: Self, size: Natural, align: Natural),
    public Field(offset: Natural, layout: Self, rest: Self),
    public Erased(rest: Self),
    public End,
    public Tagged(constructors: Self, tag: Natural, start: Natural, size: Natural, align: Natural),
    public Untagged(constructors: Self, size: Natural, align: Natural),
    public Choice(record: Self, rest: Self),
    public Last(record: Self),
    public Niche(constructors: Self, held: Natural, at: Natural, width: Natural, low: Natural, size: Natural, align: Natural),
};
public external layout: function (T: Type) -> Layout;
```

A record is a chain of `.Field(offset, layout, rest)` (a field with bytes)
and `.Erased(rest)` (a `ghost` or `tracked` field) to `.End`; the records of
several constructors are a chain of `.Choice` to `.Last`, in declaration
order. `.Tagged` has a tag of `tag` bytes at offset 0 and each record at
`start`. `.Niche` has each record at offset 0, the constructor at `held` as
its record, and the `j`-th other as the number `low + j`, below
`2^(8 width)`, in the `width` bytes at `at`.

`layout` has no body: it is the one place a type becomes data (rule 3 of
1.3). The checker computes it in conversion:

| `T` | `layout(T)` |
|---|---|
| `FixedInteger(sign, width)`, closed | `.Scalar(.Number(signed), w, w)`, `w` the bytes of the width |
| `Byte` | `.Scalar(.Byte, 1, 1)` |
| `Pointer(T)`, `Thread(R)` | `.Scalar(.Address, 8, 8)` |
| a function type that runs | `.Scalar(.Code, 8, 8)` |
| `Array(T, n)` | `.Array(layout(T), n)` |
| `Unaligned(T)` | `.Unaligned(layout(T))` |
| a type of class `ghost` or `tracked`, `Type` | `.Record(.Erased(.End), 0, 1)` |
| a type of no constructor | `.Record(.End, 0, 1)` |
| a tuple type, a `type` of one constructor | `.Record` of its fields, with the size and alignment of section 5 |
| a `type` of several constructors, decided as below | `.Tagged`, `.Niche`, `.Untagged`, or the `.Record` of the one built (section 5) |

A record is laid out where the layout of each field is known whatever the
variables it names (so `ArrayList(T)` is laid out for every `T`); a field
whose layout reads a variable leaves it stuck. A type of several
constructors is laid out where three answers do not depend on its
variables: whether it needs a tag (3.3, decided once at the declaration);
the layout of every field; and which constructor, if one, is built alone. A
constructor is not built where a field is of a `type` of no constructor; it
is built where each field's type has at its head a former whose
constructors no variable changes (a `type`, a declared type, an array, a
function, a tuple type or a sort; not a frame mark), or names only earlier
fields; a field of a type variable, an application of one, or a call stuck
on a variable leaves it waiting. Two built constructors decide that none is
alone; fewer, with one waiting, leave the type stuck. Indices are erased and
read by no layout. `layout` is stuck at a type variable, an integer of open
sign or width, a stuck field, `Text`, a declared type the table does not
hold, and a type asked inside its own layout.

`rep(value)` is a value seen through the layout of its type:

```
public Rep = function (layout: Layout) -> Type { .. };
public external rep: ghost function (T: Type = _, value: T) -> Rep(layout(T));
public rep_cells = function (T: Type = _, cells: List(Content(T))) -> List(Content(Rep(layout(T)))) { .. };
```

`Rep` of an array is the list of its cell contents; of a record, the chain
of its fields with bytes, `(head, tail)` to `Unit`; of several constructors,
`.Error` past each record before its own, then `.Ok` of its record, but the
last, which stands alone; of a scalar, `ScalarRep(kind)`, its bytes as a
`List(Byte)`, but an address, which is
`(number: Natural, reach: Natural, word: List(Byte))`. The checker computes
`rep` where `layout` computes and the value is a constructor (at an array,
`rep_cells`; at `pack(x)`, `rep(x)`; an integer, `bytes.fixed_integer_bytes`;
a `Byte` `b`, `[b]`; an address, `bytes.address_rep`, whose word is its
eight `bytes.piece`s); it is stuck at a `Thread`, a function, and an integer
or address where `bytes.lus` is not loaded. No function goes back from a
view: bytes are read as a value by a proof of `Valid` (section 3.5).

**Size and alignment.** `size(T)`, padding included, and `align(T)` of
`memory.lus` are `size_of(layout(T))` and `align_of(layout(T))`, which read
the numbers of a layout (an array's size is `count` times its element's; an
`.Unaligned` has alignment 1). They compute where the layout does, in
conversion and in 3.1, and are stuck, an atom to 3.1, where it is stuck:
`Array(Byte, size(u64))` and `Array(Byte, 8)` are one type.
`size(Array(T, n))` is above zero exactly when `n` and `size(T)` are, which
3.1 knows for open `T` and `n`. The backend lays out types by its own code,
and refuses to build where it differs from a `layout` that computes: that is
LUS9003, a defect of the compiler.

**Floats.** `f32` and `f64` are IEEE-754 binary32 and binary64, C's `float`
and `double` (section 5), one declared former of `floats.lus`, of class
`free`, reached as `std.floats`:

```
public Precision = ghost type { public Single, public Double };
public external Float: function (precision: Precision) -> free Type;
public f32 = Float(.Single);
public f64 = Float(.Double);
```

A float is its bits: `bits_of(x)`, erased, the `Natural` they spell. A float
literal is `from_bits` of its bits, a value form (sections 2.11, 2.15). The
bits are the sign, `exponent_bits` (8 or 11) and `fraction_bits` (23 or 52).
`floats.lus` defines over bits `b` at precision `p`: `sign_place(p)`,
`sign_bit`, `unsigned_bits`, `exponent_field`, `fraction_field`, and
`class_of`, which is `.Nan` or `.Infinite` for an exponent of all ones
(fraction nonzero or zero), `.Subnormal` or `.Zero` for an exponent of zero,
and `.Normal` otherwise. Each operation is an external, one instruction,
with the precision a key found from an operand; `b(x)` is `bits_of(x)`:

| Extern | What it gives |
|---|---|
| `to_bits(x)` | `(bits, same)` with `Equal(natural(bits), b(x))` |
| `from_bits(bits)` | `(x, same)` with `Equal(b(x), natural(bits))` |
| `equal_bits_give_equal_naturals(a, b, same)` | `Equal(a, b)` from `Equal(b(a), b(b))` |
| `negation(x)` | `Equal(b(result), natural_total_remainder(natural_sum(b(x), sign_place(p)), power_of_two(bits(width_of(p)))))` |
| `absolute(x)` | `Equal(b(result), unsigned_bits(p, b(x)))` |
| `copy_sign(x, y)` | `Equal(b(result), natural_sum(unsigned_bits(p, b(x)), natural_product(sign_bit(p, b(y)), sign_place(p))))` |
| `is_negative(x)` | `Decision(Equal(sign_bit(p, b(x)), 1))` |
| `is_nan`, `is_infinite`, `is_zero`, `is_subnormal` | `Decision(Equal(class_of(p, b(x)), .Nan))`, and so on |
| `decide_before`, `decide_before_or_same`, `decide_same`, `decide_not_same` | `Decision` of `Before(a, b)`, `BeforeOrSame(a, b)`, `Same(a, b)`, `Not(Same(a, b))` |
| `to_integer(x)` | `(n, same)` with `Equal(integer(n), saturated(sign, width, p, b(x)))` |
| `from_integer(n)` | `(x, same)` with `Equal(b(x), rounded(p, integer(n)))` |
| `to_precision(x)` | `(result, same)` with `Gives(q, converted_outcome(p, q, b(x)), b(result))` |

A comparison reads `order_key(p, b)` (`sign_place(p)` plus the unsigned
bits, or less them where the sign is set, so the two zeros share a key):
`Before` is that neither is a NaN and `NaturalLess` of the keys,
`BeforeOrSame` has `NaturalLessOrEqual`, `Same` has `Equal`; every
comparison with a NaN is `.No`, but `decide_not_same`, which is `.Yes`.
`saturated`
sends a NaN to zero, an infinity or a value out of range to the nearest end,
and rounds others toward zero; `rounded` is the nearest float, ties to even.
`to_integer` takes sign and width as keys after the precision, and
`from_integer` the precision after them; `to_precision` takes `p` then `q`,
and `converted_outcome` is a NaN of a NaN, the infinity of its sign of an
infinity, and otherwise `nearest(q, sign, value_top(p, b), value_bottom(p,
b))`. On literals each test and comparison computes to `.Yes` or `.No` with
its proof, read from `floats.lus` by the checker and the kernel alike.

A finite float (`Finite(p, b)`) is the rational `value(p, b)`, of numerator
`value_top` and denominator `value_bottom`, a power of two; `value` forgets
the sign of zero, and a statement about a non-finite float owes `Finite`.
`round(p, mode, x)` gives the bits of the float a rational rounds to, with
`mode` one of `.Nearest` (ties to even), `.Down`, `.Up`, `.TowardZero`, and
`round_fraction` does it for `n / d`; zero rounds to +0.0, and the sign is
otherwise that of `x`. It is built from `binary_logarithm`, `field_of`,
`round_magnitude`, `round_increment` and `overflow` (an infinity, or the
largest finite float when rounding toward zero), and computes on literals.

**Arithmetic.** Each operation is one LLVM instruction or intrinsic, owes
nothing, and gives `(result, same)` with `same: Gives(p, outcome,
b(result))`, where an `Outcome` is `.Bits(n)` (`Equal(b(result), n)`) or
`.Nan` (any NaN):

| Extern | Its outcome |
|---|---|
| `float_sum(a, b)` | `sum_outcome(p, b(a), b(b))` |
| `float_difference(a, b)` | `difference_outcome(p, b(a), b(b))` |
| `float_product(a, b)` | `product_outcome(p, b(a), b(b))` |
| `float_quotient(a, b)` | `quotient_outcome(p, b(a), b(b))` |
| `square_root(x)` | `root_outcome(p, b(x))` |
| `fused_multiply_add(a, b, c)` | `fused_outcome(p, b(a), b(b), b(c))` |

Each outcome is IEEE-754's in the default environment: a finite result is
the exact one rounded by `nearest`, with the signs of zero as IEEE-754 gives
them, and a square root by `root_bits`; the payload and sign of a NaN are
not said. On literals an operation with outcome `.Bits(n)` computes to the
literal of `n`; one with outcome `.Nan` is stuck in a `constant` (LUS2029).
`std.rounding` proves, from these definitions, IEEE-754's bounds on the
error of a rounding and of each operation, exactness for small integers and
Sterbenz's lemma, and that `square_root` is correctly rounded.

**Vectors.** `simd.lus`, reached as `std.simd`, declares a former of class
`free` in the backend's table:

```
public Lanes = ghost type { public X2, public X4, public X8, public X16, public X32, public X64 };
public external Vector: function (sign: Sign, width: Width, lanes: Lanes) -> free Type;
public u32x4 = Vector(.Unsigned, .Bits32, .X4);
```

A vector is `count(lanes)` integers, lane 0 at the lowest address, aligned
to the lesser of its size and 16 bytes (section 5). `lane(v, i)`, erased, is
`pattern` of lane `i`, 0 past the last; lanes determine the vector
(`vector_injective`), and `vector_bits` reads them as one number. Where a
vector is expected, a list literal of exactly `count(lanes)` items of the
lane type builds one (another count is LUS2001; `[e; n]` builds none): it is
`splat` of item 0 then `insert` of each next item in order, running as
those calls do; it is a value form where all items are literals, and the
checker computes it to one where all are closed (section 2.15). `lane` computes on `splat` and `insert` at a closed
index below the count.

Each operation is an external, one instruction or intrinsic, with sign,
width and count as keys, stated lane by lane as the scalar operation of
`fixed_integers.lus` on that lane. With `l(v)` lane `i`, `w` the width in
bits and `val` the value of bits at the sign:

| Extern | Lane `i` of the result |
|---|---|
| `splat(x)` | `pattern(x)` |
| `extract(v, i, inside)` | the integer `x` with `Equal(pattern(x), lane(v, natural(i)))` |
| `insert(v, i, x, inside)` | `pattern(x)` at `natural(i)`, `l(v)` elsewhere |
| `shuffle(a, b, indices, inside)` | `shuffled(a, b, content_at(indices, i))` |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | `natural_total_remainder(natural_sum(l(a), l(b)), power_of_two(w))`, and so on |
| `fixed_integer_minimum`, `fixed_integer_maximum` | `val` of it is `integer_minimum(val(l(a)), val(l(b)))`, or `integer_maximum` |
| `and`, `or`, `xor` | `bitwise(.And, w, l(a), l(b))`, and so on |
| `not(a)` | `truncated_difference(truncated_difference(power_of_two(w), 1), l(a))` |
| `shift_left`, `shift_right` | as the scalar shifts, owing `NaturalLess(l(b), w)` in every lane |
| `rotate_left`, `rotate_right` | `rotation(w, natural_total_remainder(l(b), w), l(a))`, and its complement |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros` | `ones`, `leading_zeros`, `trailing_zeros` of `l(a)` |
| `swap_bytes`, `reverse_bits` | `reverse_digits(8, natural_total_quotient(w, 8), l(a))`, `reverse_digits(1, w, l(a))` |
| `less(a, b)`, `equal(a, b)` | a mask lane, all ones where it holds |
| `select(mask, a, b)` | `pick(top_set(width, l(mask)), l(a), l(b))` |
| `reduce_sum`, `reduce_and`, `reduce_or`, `reduce_xor`, `reduce_minimum`, `reduce_maximum` | one integer, folded from lane 0 |

The indices of `shuffle` are a key, `indices: constant Array(u32,
count(out))`, naming lanes of `a` then `b`; `inside` computes on them. A
vector is read and written in a cell as any `free` value, and from the cells
of an array of its lane type at index `i` by `load_lanes` and `store_lanes`
(lane `j` is cell `i + j`), which owe the range inside the array, and for
the load that its cells are `Filled`; the aligned forms also owe
`Aligned(Vector(sign, width, lanes), at)` and an index that is a multiple of
the count. A vector never crosses to C.

**Parts.** `Part`, of class `ghost` in `memory.lus`, is the positive
rationals as continued fractions, so equal parts are one value:

```
public Above = ghost type { Last(n: Natural), More(n: Natural, rest: Self) };
public Part = ghost type { Whole(n: Natural), Fraction(whole: Natural, rest: Above) };
```

`.Whole(n)` is `n + 1` and `.Fraction(w, rest)` is `w + 1/rest`; `.Last(n)`
is `n + 2` and `.More(n, rest)` is `n + 1 + 1/rest`. The constructors are
not exported. Where a `Part` is expected, `1` and `m/n` are literals,
written as their spelling, and stand in types. `part_sum`, `part_half`,
`part_product(outer, inner)` (the part of a token held in a content whose
access has part `outer`), `PartLessOrEqual` and `PartLess` are definitions
over `part_top` and `part_bottom` in lowest terms, decided by 3.1. Any part
reads; part 1 writes, moves out and ends a cell. How parts are split and
joined is section 4.6.

**Rationals.** `Rational` of `rationals.lus` (`std.rationals`), of class
`ghost`, is data, so equal rationals are one value:

```
public Rational = ghost type { public Zero, public Positive(part: Part), public Negative(part: Part) };
```

`.NonNegative(n)` is a natural as an integer, and `rational_of_integer` an
integer as a rational. The functions read a rational as `rational_top(x)`
over `rational_bottom(x)` in lowest terms and give their result by
`rational_fraction`: `rational_sum`, `rational_difference`,
`rational_product`, `rational_negation`, `rational_absolute`,
`rational_inverse` and `rational_quotient` (both `0` at a zero divisor), and
the orders `RationalLessOrEqual` and `RationalLess`. 3.1 decides what is
linear over rationals; `rationals.lus` proves the field and order laws for
the rest.

**One address at another type.** `retype` gives the same address at another
type, no larger. It takes no token and is no instruction:

```
public external retype: function (T: Type = _, U: Type, at: Pointer(T), fits: size(U) <= size(T) = _) -> Pointer(U);
```

Its laws, and nothing else, are known: `retype_same` (`retype(U = T, at)`
is `at`), `retype_retype` (two are the second alone), `address_retype` (the
number is kept), and `offset_zero_is_retype` (the first `k` cells of an
array are its `retype` to `Array(T, k)`). The address of a field is never a
`retype` of its record's, even at offset 0: an access at one is never one
at the other.

**The record of a field.** `outer` is C's `container_of`:

```
public external outer: function (F: Type = _, at: Pointer(F), field: ghost Pointer(F), is: Equal(at, field) = _) -> Pointer(F);
```

`field`, erased, must be in normal form the address of a field of a record
or of a variant's constructor, `node.link.pointer` (LUS2011 otherwise). The
call is typed as a `Pointer` of that record, is its address by conversion,
and runs as `at` less the field's offset.

**The number of an address.** Four functions of `memory.lus`:

```
public external address: function (T: Type = _, at: Pointer(T)) -> u64;

public external with_address: function (
    T: Type = _,
    at: Pointer(T),
    a: u64,
    not_null: natural(a) != 0 = _,
    fits: a + size(T) < power_of_two(64) = _,
) -> (to: Pointer(T), same: address(at = to) == a);

public external Exposed: function (T: Type = _, at: Pointer(T)) -> ghost Type;

public external expose: function (
    T: Type = _,
    at: Pointer(T),
    content: Content(T) = _,
    part: Part = _,
    sized: 0 < size(T) = _,
    access: Access(at, content, part = part) = _,
) -> (number: u64, same: number == address(at), exposed: Exposed(at), access);

public external from_exposed: function (T: Type = _, a: u64, at: ghost Pointer(T), content: Content(T) = _,
                                   part: Part = _, exposed: Exposed(at) = _,
                                   same: natural(a) == natural(address(at)) = _,
                                   access: Access(at, content, part = part) = _)
    -> (back: Pointer(T), is: Equal(back, at), access);
```

`address` exposes nothing. `with_address` moves an address within its
allocation; no access is at the result unless a law says which address it
is. `expose` takes a token, being no function of its argument (rule 6 of
1.3), and only a cell with a size is exposed. `from_exposed` is the only way
from a number to an address: the access proves the cell is still there, and
so the only one at that number. `==` on addresses compares numbers (section
2.12). `with_address_same` (an address moved to its own number is itself)
and `with_address_twice` (two moves are the second) are declared, each
taking the premises of its moves, and
`moving_back_to_own_number_restores_address` is proved from them. Since
`placed` (section 4.6) gives an access's address its alignment,
`Aligned(T, at)` lets 3.1 decide that the low bits of its number are zero:
`tagged.lus` keeps a bit there by `+`, `%`, `-` and `with_address`, and 3.1
decides `fits`.

**Bytes.** Raw memory is cells of `Byte`, declared in the prelude, one byte
in the backend's table, of class `free`; a `Byte` is a number or one byte
of an address, and no operator takes one.

```
public external Byte: free Type;
```

- `bytes.number(n)`, with `n: u8`, is that byte and is nothing at run time;
  `bytes.piece(of, k)`, erased, is byte `k` of an address; `bytes.value(b)`
  is the `u8` of any byte (laws `value_number`, `value_piece`), and exposes
  nothing.
- A byte nothing defined is the content `.Uninitialized` (LUS4005): memory
  is a `List(Content(Byte))`. `Array(Byte, n)` is raw memory, handled as
  any array. A cell of `u8` holds a number, never a piece of an address.
- `to_bytes(value)`, erased, is the `size(T)` contents of `Byte` a value is,
  `.Uninitialized` at padding and at empty cells of its arrays
  (`length_of_bytes_is_size`). `content_bytes(content)` is that of a
  content, an erased `Array(Byte, size(T))`. `from_bytes(valid)`, erased, is
  the value a proof `valid: Valid(T, bytes)` holds (section 3.5), with
  `bytes` implicit; `from_to_bytes` says it undoes `to_bytes` of a filled
  value.
- `bytes_of(at)` is `retype` of `at` to `Array(Byte, size(T))`; the access
  to a cell is an access there with content `content_bytes` of its content,
  an `Access` like any other (section 4.6). `value_at(raw)` is `retype` back
  to `T`; an access at `raw` with content `bytes` is an access to a cell of
  `T` with content `from_bytes(valid)` where `Valid(T, bytes)`,
  `Aligned(T, raw)` and `Kept(T, bytes, part)` hold; all-`.Uninitialized`
  bytes are an empty cell and owe no `Valid`. The two undo each other, and
  the checker goes between them where bytes or the value are asked.
- `Aligned(T, at)` of `memory.lus` is
  `Equal(natural_total_remainder(natural(address(at)), align(T)), 0)`;
  `placed` gives it of an access, and `bytes_of` keeps it.
- A **narrower cell** `retype(U, at)` is the first `size(U)` bytes of the
  cell at `at` taken as a `U`, as the bytes give a cell, when
  `Valid(U, bytes)` and `Kept(U, bytes, part)` hold; it is mended back from
  them (`prefix_is_retype`, `bytes_of_retype_is_prefix`,
  `bytes_of_valid_value`).
- Only the eight pieces of one address, in order, are `Valid` at a
  `Pointer`, where the address is not null and a cell of `T` there ends
  below `2^64`; a number becomes an address only by `with_address` or
  `from_exposed`.
- `copy_bytes` is `memcpy`: it reads through any part, writes through the
  whole access, and copies undefined bytes and pieces of addresses as they
  are. `freeze_bytes` is load, `freeze`, store: it leaves
  `contents(numbers(values))` of some `values` as long as the bytes.
- `Unaligned(T)`, `T: free Type`, of class `free`, is `T` at alignment 1;
  `pack` and `unpack` go between them, no instruction, and keep the bytes.
  A packed record is read and written by its fields at alignment 1.
- A union is a cell of bytes: there is no union type.

What is trusted is the table of layouts, the byte order of the target, what
LLVM says of `load`, `store`, `memcpy` and `freeze`, and IEEE-754.

**What is built in.** Three forms of memory are built into the checker
(section 0): the cell of a local with its address, whole access and frame
mark; the address of a field; and the cut of an access by field, with its
shell and mend. `Pointer` and `Array` name them, and a new record adds no
`external`; `Access`, `Shell` and `Frame` are `tracked` by their type
(section 1.2). Everything else of this section is an `external` of the
library.

### 2.11 Literals

A decimal literal is typed by the expected type: `Natural`, `Integer`, an
integer type whose sign and width are closed, a float type, or a `Part`. A
literal is a value form (section 2.15).

- A literal that does not fit its integer type is LUS2015, except where no
  value reaches (below).
- No integer type is the default. In code that runs, a literal that nothing
  gives a type is LUS2002, "cannot infer".
- A literal whose type is an unknown waits for the end of its definition, as
  any unknown does (section 2.3), and is checked to fit then.
- Where nothing runs, a literal that nothing gives a type is a `Natural`, or an
  `Integer` where it is negative: `1 < 2` there is `NaturalLess(1, 2)`. At the
  end of a definition the literals are decided first, then the binders that
  the table of instances fills (section 4.7); what is still open is LUS2002.
- Where the sign or the width of the expected type is a key (section 2.15),
  the literal stands as a `match` on the key, one immediate in each copy, and
  has to fit each integer type the keys can give (LUS2015 at the first that it
  does not): `300` does not fit `FixedInteger(.Unsigned, width)`.
- Where the hypotheses in scope refute themselves no value reaches, and a
  literal that does not fit is no error: it stands as the `match` with no
  branch on a proof of `Empty` from them (section 3). With `fits: 300 <
  power_of_two(bits(width))` in scope, `300` at `FixedInteger(.Unsigned,
  width)` checks.
- `-` right before a number where an operand starts is part of the literal. A
  negative literal is an `Integer` or a value of a signed type: at an unsigned
  type it does not fit (LUS2015), and at `Natural` it is a value of another
  type (LUS2001). There is no unary minus: the negation of `x` is `0 - x`.

**Integers.** There is one integer type for each sign and width, all of one
declared former of `fixed_integers.lus`, of class `free`:

```
public Sign = ghost type { public Unsigned, public Signed };
public Width = ghost type { public Bits8, public Bits16, public Bits32, public Bits64 };

public external FixedInteger: function (sign: Sign, width: Width) -> free Type;

public u8 = FixedInteger(.Unsigned, .Bits8);
public i64 = FixedInteger(.Signed, .Bits64);
```

Its eight definitions are `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32` and
`i64`. `u64` is the integer of a count of cells and of an index: every target
of section 5 is of 64 bits. There is no integer of 128 bits. `FixedInteger` is
injective (section 3.4). `bits(width)` is the number of bits of a width, a
`Natural`.

```
public external natural: function (width: Width = _, x: FixedInteger(.Unsigned, width)) -> Natural;
public external integer: function (sign: Sign = _, width: Width = _, x: FixedInteger(sign, width)) -> Integer;
```

`natural(x)` is the value of an unsigned integer, and `integer(x)` the value of
an integer of either sign. `integer_low(width)` is the lowest value of a signed
type and `integer_high(width)` one past its highest; `range_low(sign, width)`
and `range_high(sign, width)` are the same of either sign, an unsigned type
going from zero to below `power_of_two(bits(width))`. The laws:

- `integer_natural`: `Equal(integer(x), .NonNegative(natural(x)))` of an
  unsigned `x`;
- `integer_range_low` and `integer_range_high`: every integer lies between the
  two bounds of its type;
- `integer_injective`: two integers of one type with the same value are one;
- proved from those: `unsigned_value_is_below_power_of_two`,
  `NaturalLess(natural(x), power_of_two(bits(width)))`, and
  `equal_naturals_give_equal_unsigned`, `integer_injective` over `natural`.

**The operations.** Every operation on integers is an external of
`fixed_integers.lus`, one instruction each (section 5):

| Externs | What each is |
|---|---|
| `fixed_integer_sum`, `fixed_integer_difference`, `fixed_integer_product`, `fixed_integer_quotient`, `fixed_integer_remainder` | `+`, `-`, `*`, `/`, `%`: owe what 2.12 says, and give the result with `Is` |
| `and`, `or`, `xor`, `not` | the bits of two integers combined, or of one flipped |
| `shift_left`, `shift_right` | the bits shifted by a count below the width |
| `decide_fixed_integer_less`, `decide_fixed_integer_less_or_equal`, `decide_fixed_integer_equal`, `decide_fixed_integer_not_equal` | `<`, `<=`, `==`, `!=`, each a `Decision` of `FixedIntegerLess(a, b)`, `FixedIntegerLessOrEqual(a, b)`, `Equal(a, b)` or `Not(Equal(a, b))` |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | owe nothing; the value modulo `power_of_two` of the width |
| `checked_sum`, `checked_difference`, `checked_product`, `checked_quotient`, `checked_remainder`, `checked_shift_left`, `checked_shift_right` | decide when the program runs what the operation owes, and give a `Result` whose `.Error` carries the refutation |
| `convert`, `checked_convert`, `wrapping_convert` | the conversions (below) |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros`, `swap_bytes`, `reverse_bits` | how many ones; how many zeros above the highest one, and below the lowest one, the width where there is none; the bytes, and the bits, in the other order. A count has the type of the operand |
| `fixed_integer_minimum`, `fixed_integer_maximum` | the lesser and the greater |
| `rotate_left`, `rotate_right` | the bits turned by a count modulo the width |
| `wide_product`, `sum_with_carry`, `difference_with_borrow` | on unsigned integers, a result in two words |

Each is declared once for the eight types, with the sign and the width as keys
(section 2.15) that a call finds from the type of an operand; where both
operands are literals the call writes them. `wide_product`, `sum_with_carry`
and `difference_with_borrow` have the width as their one key:

```
public external fixed_integer_sum: function (
    sign: constant Sign = _,
    width: constant Width = _,
    a: FixedInteger(sign, width),
    b: FixedInteger(sign, width),
    fits: Fits(.Sum, a, b),
    under: Under(.Sum, a, b),
) -> (sum: FixedInteger(sign, width), same: Is(.Sum, sum, a, b));
```

What an operation owes and gives is a former of `fixed_integers.lus` that
`match`es on the sign, so at a call it is one branch: a fact about `Natural` on
an unsigned type, about `Integer` on a signed one. A binder whose branch is
`Unit` is left out (section 2.3).

| Former | On an unsigned type | On a signed type |
|---|---|---|
| `Is(operation, result, a, b)` | `Equal(natural(result), natural_operation(operation, natural(a), natural(b)))` | `Equal(integer(result), integer_operation(operation, integer(a), integer(b)))` |
| `Fits(operation, a, b)` | for `.Difference`, `NaturalLessOrEqual(natural(b), natural(a))`; for any other, `NaturalLess(natural_operation(operation, natural(a), natural(b)), power_of_two(bits(width)))` | `IntegerLessOrEqual(integer_low(width), integer_operation(operation, integer(a), integer(b)))` |
| `Under(operation, a, b)` | `Unit` | `IntegerLess(integer_operation(operation, integer(a), integer(b)), integer_high(width))` |
| `Misses(operation, a, b)` | `Not(Fits(operation, a, b))` | a function from `Fits(operation, a, b)` to `Not(Under(operation, a, b))` |
| `FixedIntegerLess(a, b)` | `NaturalLess(natural(a), natural(b))` | `IntegerLess(integer(a), integer(b))` |
| `FixedIntegerLessOrEqual(a, b)` | `NaturalLessOrEqual(natural(a), natural(b))` | `IntegerLessOrEqual(integer(a), integer(b))` |
| `NotZero(b)` | `Not(Equal(natural(b), 0))` | `Not(Equal(integer(b), 0))` |
| `Divides(a, b)` | `Unit` | a function from `Equal(integer(a), integer_low(width))` to `Not(Equal(integer(b), -1))` |
| `DivisionMisses(a, b)` | `Equal(natural(b), 0)` | a function from `Not(Equal(integer(b), 0))` to `Equal(integer(a), integer_low(width))` and `Equal(integer(b), -1)` |
| `Counts(b)` | `Unit` | `IntegerLessOrEqual(0, integer(b))` |
| `Shifts(b)` | `NaturalLess(natural(b), bits(width))` | `IntegerLess(integer(b), .NonNegative(bits(width)))` |
| `ShiftMisses(b)` | `Not(Shifts(b))` | a function from `Counts(b)` to `Not(Shifts(b))` |
| `ShiftedRight(result, a, b)` | `Equal(natural(result), natural_total_quotient(natural(a), power_of_two(shift(b))))` | `Equal(integer(result), floored_quotient(integer(a), power_of_two(shift(b))))` |
| `Complement(result, a)` | `Equal(natural(result), truncated_difference(truncated_difference(power_of_two(bits(width)), 1), natural(a)))` | `Equal(integer(result), integer_difference(-1, integer(a)))` |
| `Minimum(result, a, b)` | `Equal(natural(result), natural_minimum(natural(a), natural(b)))` | `Equal(integer(result), integer_minimum(integer(a), integer(b)))` |
| `Maximum(result, a, b)` | `Equal(natural(result), natural_maximum(natural(a), natural(b)))` | `Equal(integer(result), integer_maximum(integer(a), integer(b)))` |

- `Arithmetic` is `.Sum`, `.Difference`, `.Product`, `.Quotient` and
  `.Remainder`. `natural_operation(operation, a, b)` is `natural_sum`,
  `truncated_difference`, `natural_product`, `natural_total_quotient` or
  `natural_total_remainder` of two `Natural`, and `integer_operation` the same
  of two `Integer`.
- `shift(b)` is the count of a shift: `natural(b)`, and `magnitude(integer(b))`
  on a signed type.
- `pattern(x)` is the bits of an integer as a number below `power_of_two` of its
  width: `natural(x)`, and `modulo(integer(x), power_of_two(bits(width)))` on a
  signed type. The operations on bits, `shift_left` and the wrapping forms give
  an equation over it: `and` gives `Equal(pattern(result), bitwise(.And,
  bits(width), pattern(a), pattern(b)))`.

The operations called by name owe nothing, except the carry of
`sum_with_carry` and the borrow of `difference_with_borrow`, which owe
`NaturalLessOrEqual(natural(carry), 1)`. With `w` for `bits(width)`, each gives
its result with:

| Extern | Its equation |
|---|---|
| `not(a)` | `Complement(result, a)` |
| `count_ones(a)` | `Equal(integer(count), .NonNegative(ones(w, pattern(a))))` |
| `count_leading_zeros(a)` | `Equal(integer(count), .NonNegative(leading_zeros(w, pattern(a))))` |
| `count_trailing_zeros(a)` | `Equal(integer(count), .NonNegative(trailing_zeros(w, pattern(a))))` |
| `swap_bytes(a)` | `Equal(pattern(result), reverse_digits(8, natural_total_quotient(w, 8), pattern(a)))` |
| `reverse_bits(a)` | `Equal(pattern(result), reverse_digits(1, w, pattern(a)))` |
| `fixed_integer_minimum(a, b)`, `fixed_integer_maximum(a, b)` | `Minimum(result, a, b)`, `Maximum(result, a, b)` |
| `rotate_left(a, b)` | `Equal(pattern(result), rotation(w, natural_total_remainder(pattern(b), w), pattern(a)))` |
| `rotate_right(a, b)` | `Equal(pattern(result), rotation(w, truncated_difference(w, natural_total_remainder(pattern(b), w)), pattern(a)))` |
| `wide_product(a, b)` | `(low, high)` and `Equal(natural_sum(natural(low), natural_product(natural(high), power_of_two(w))), natural_product(natural(a), natural(b)))` |
| `sum_with_carry(a, b, carry)` | `(sum, carry_out)` and `Equal(natural_sum(natural(sum), natural_product(natural(carry_out), power_of_two(w))), natural_sum(natural_sum(natural(a), natural(b)), natural(carry)))` |
| `difference_with_borrow(a, b, borrow)` | `(difference, borrow_out)` and `Equal(natural_sum(natural(difference), natural_sum(natural(b), natural(borrow))), natural_sum(natural(a), natural_product(natural(borrow_out), power_of_two(w))))` |

**Conversions.** No value of one integer type stands where another is
expected. Three externals go from any integer type to any other:

```
public external convert: function (
    from_sign: constant Sign = _,
    from_width: constant Width = _,
    sign: constant Sign = _,
    width: constant Width = _,
    x: FixedInteger(from_sign, from_width),
    fits: range_low(sign, width) <= x = _,
    under: x < range_high(sign, width) = _,
) -> (to: FixedInteger(sign, width), same: integer(to) == integer(x));

public external checked_convert: function (
    from_sign: constant Sign = _,
    from_width: constant Width = _,
    sign: constant Sign,
    width: constant Width,
    x: FixedInteger(from_sign, from_width),
) -> Option((to: FixedInteger(sign, width), same: integer(to) == integer(x)));

public external wrapping_convert: function (
    from_sign: constant Sign = _,
    from_width: constant Width = _,
    sign: constant Sign,
    width: constant Width,
    x: FixedInteger(from_sign, from_width),
) -> (to: FixedInteger(sign, width), same: pattern(to) == modulo(x, power_of_two(bits(width))));
```

`convert` finds the target from the expected type or is written it, keeps the
value, and owes that it fits, holes of 3.1. `checked_convert` gives `.None`
where it does not fit. `wrapping_convert` cuts the bits to the target width or
extends them by the sign of the source.

**Floats.** A literal with a point and a digit on each side of it, or with an
exponent (`e` or `E` and a decimal number with a sign or none), is a float
literal: `1.5`, `-0.25`, `6.02e23`. Where a float is expected, a literal with
no point and no exponent is the float of the same number. The type is `f32` or
`f64` by the expected type, or `Float(precision)` with the precision a key,
one literal for each value of the key. The value is the float nearest the
decimal number, a tie to the even last digit, an infinity past the largest
finite float (IEEE 754): `0.1` is the `f64` of bits `4591870180066957722`, and
`-0.0` has the sign bit set. It stands as `from_bits(precision = p, bits =
n).x` of those bits, a value form, so the kernel reads nothing of the decimal.
A number right after a `.` is never a fraction: `pair.0.1` is a path.

**Parts.** Where a `Part` is expected, `1` and `m/n` with `m` and `n` not zero
are literals; `m/n` is one literal, no operator, so it stands in a type
(section 2.10). A zero in either place is LUS2039. Where nothing runs and
nothing is expected, `m/n` waits: it is a `Part` where anything ties it to one
by the end of its definition, and the quotient of two `Natural` otherwise. In
code that runs it is `/` of two literals.

**Strings.** A string literal is a `Pointer(Text)`: the address of its bytes,
ending in a zero byte, in read-only static data. In an erased position it is
those bytes, a `Text`. `Frozen(literal, bytes)` holds of it (section 4.6).

**Lists and arrays.** `[a, b, c]` is a literal of `List(T)`, of `Array(T, 3)`,
or of a `Vector` (section 2.10), by the expected type; `[]` is the empty one.
`[e; n]` is `replicate(n, e)`; `e` is of class `free`, or `.Uninitialized`, and
one of class `linear` is used `n` times (LUS4001). The checker keeps
`replicate(n, e)` with a closed `n`, and `update` at a closed index over it, as
calls: a `match` unfolds one copy at a time, and `length`, `content_at` at a
closed index and the equality of two repeats are each one step. So `[0;
100000]` costs the checker what `[0; 4]` does.

**`.Uninitialized`** is the content of an empty cell, a constructor of
`Content(T)` (section 2.10). It is written in types, in `[.Uninitialized; n]`
and for a field of a constructor written into a cell, never as a value: a value
is never half built (LUS2024).

**`Natural`.** `Natural` is declared in the prelude with `Zero` and
`Successor`, and closed values are kept in binary: `3` is
`.Successor(.Successor(.Successor(.Zero)))`. Its functions are definitions of
the prelude:

| | |
|---|---|
| `natural_sum(a, b)`, `natural_product(a, b)` | the sum and the product |
| `truncated_difference(a, b)` | the difference, `0` where `b` is above `a` |
| `half(n)` | `n / 2`, rounded down |
| `power_of_two(w)` | 2 to the power `w` |
| `natural_total_quotient(a, b)`, `natural_total_remainder(a, b)` | the quotient rounded down, and the remainder; by `0`, `0` and `a` |
| `bitwise(operation, w, a, b)` | `.And`, `.Or` or `.Xor`, a `Bitwise`, on the low `w` bits of `a` and `b` |
| `natural_minimum(a, b)`, `natural_maximum(a, b)` | `truncated_difference(a, truncated_difference(a, b))` and `natural_sum(b, truncated_difference(a, b))` |
| `ones(w, n)` | how many of the low `w` bits of `n` are ones |
| `leading_zeros(w, n)`, `trailing_zeros(w, n)` | of `n` below `power_of_two(w)`, the zeros above its highest one, and below its lowest one; `w` where `n` is zero |
| `reverse_digits(d, k, n)` | the low `k` digits of `n` in base `power_of_two(d)`, in the other order |
| `rotation(w, s, n)` | `n` below `power_of_two(w)` turned left by `s`, at most `w` |
| `NaturalLessOrEqual(m, n)`, `NaturalLess(m, n)` | the orders |

On closed values these compute in binary, each in one step: `NaturalLess(4095,
4096)` is `Unit` at once. Where both sides of an order carry a closed offset, a
tower of `.Successor` or a closed first argument of `natural_sum`, the steps
that peel it are taken in one: `k + x <= j + y` is `x <= (j - k) + y` where `j
>= k`, and `(k - j) + x <= y` otherwise. These are rules of reduction: a call
of an order stays the call until it is computed, so 3.1 and the bounds of a
`depth` read it by its head.

`ones`, `leading_zeros`, `trailing_zeros` and `reverse_digits` are stuck on an
`n` that is not closed, atoms of 3.1; the lemmas `ones_are_at_most_width`,
`leading_zeros_are_below_width` and `trailing_zeros_are_below_width` bound
them. `rotation` takes nothing apart, so 3.1 reads it through its body.

**`Integer`.** `Integer`, in the prelude, has two constructors,
`.NonNegative(value)` with `value: Natural`, and `.Negative(predecessor)`, the
number `-(predecessor + 1)`, so every integer has one spelling: `-1` is
`.Negative(0)`. Closed values are kept in binary. Its functions:

| | |
|---|---|
| `signed_difference(a, b)` | `a - b` of two `Natural` |
| `integer_negation(x)`, `magnitude(x)` | the negation, and the distance from zero, a `Natural` |
| `integer_sum(x, y)`, `integer_difference(x, y)`, `integer_product(x, y)` | the sum, the difference, the product |
| `integer_total_quotient(x, y)`, `integer_total_remainder(x, y)` | the quotient rounded towards zero, and the remainder with the sign of `x`, as the machine divides |
| `floored_quotient(x, m)`, `modulo(x, m)` | with `m: Natural`, the quotient rounded down, and the remainder, a `Natural`: `-1` and `m` give `-1` and `m - 1` |
| `integer_minimum(x, y)`, `integer_maximum(x, y)` | the lesser and the greater |
| `IntegerLessOrEqual(x, y)`, `IntegerLess(x, y)` | the orders, of class `ghost` |

**What the checker treats specially** is the definitions of `prelude.lus`,
`fixed_integers.lus` and `memory.lus` themselves: `Natural`, `natural_sum`,
`truncated_difference`, `half`, `power_of_two`, `natural_product`,
`natural_total_quotient`, `natural_total_remainder`, `Integer` with its
functions and orders, `natural`, `integer`, `Equal`, `NaturalLessOrEqual`,
`NaturalLess`, `Not`, `List`, `length`, `replicate`, `update`, `contents`,
`content_at`, `Accessible`, `every_natural_is_accessible`, `Full`, `Part` with
its functions and orders, `size`, `align`, and the externals of
`fixed_integers.lus` that compute. A local definition with one of those names
is just another function. On a literal, `natural` and `integer` reduce to the
same literal, so `natural(1)` and `.Successor(.Zero)` are definitionally equal.

### 2.12 Operators

The operators are `+`, `-`, `*`, `/` and `%`, and the comparisons `<`, `<=`,
`>`, `>=`, `==` and `!=`. The table is fixed: no user type can use them, so an
operator is never a hidden call. How they bind is section 2.1. The expected
type says which operation an operator is, and its position whether it runs:

- Where a sort is expected, a comparison is its proposition (**Propositions**,
  below). Anywhere else it decides it: its value is a `Decision`.
- Where a `Natural` or an `Integer` is expected, or nothing is and an operand
  is a `Natural`, an `Integer` or a constructor of one, an operator of
  arithmetic is the function of that number (**Numbers**, below).
- Anywhere else it is the machine's, on the eight integer types and the two
  float types, and `==` and `!=` on two addresses: sugar for an external of
  `fixed_integers.lus`, `floats.lus` or `memory.lus`, one instruction (section
  5), erased in an erased position.

**Integers.** An operator of the machine takes two operands of one integer
type; the keys of its external come from that type, and an arithmetic result
has it. An operand with no type of its own, a literal or a `match` or block
whose value is one, takes the type of the other, and the type expected of an
arithmetic operator reaches its operands. A comparison says nothing of its
operands: two literals there are LUS2002. Two operands of two types are a type
error; one is converted by name (section 2.11).

What each owes is a hole, decided by 3.1, stated with the formers of 2.11:

| Operator | Extern | Owes |
|---|---|---|
| `a + b`, `a - b`, `a * b` | `fixed_integer_sum`, `fixed_integer_difference`, `fixed_integer_product` | that the result fits: `Fits` and `Under` of the operation. A product of two variables is one atom of 3.1, so it needs a fact in scope that bounds it |
| `a / b`, `a % b` | `fixed_integer_quotient`, `fixed_integer_remainder` | `NotZero(b)`, and on a signed type `Divides(a, b)`: not the lowest value divided by `-1` |
| `a < b`, `a <= b` | `decide_fixed_integer_less`, `decide_fixed_integer_less_or_equal` | nothing |
| `a > b`, `a >= b` | the same, of `b` and `a` | nothing |
| `a == b`, `a != b` | `decide_fixed_integer_equal`, `decide_fixed_integer_not_equal` | nothing |

Operands run left to right, so `f() > g()` runs `f` first. `+` does not wrap
and does not trap: it compiles only where the sum is proved to fit, and the
error is the counterexample; otherwise the program calls a checked or a
wrapping form by name (section 2.11). The arithmetic operators leave `Is` of
2.11; on a signed type `/` and `%` compute `integer_total_quotient` and
`integer_total_remainder`.

No operator stands for an operation of bits: `and`, `or`, `xor`, `not`,
`shift_left` and `shift_right` are called by name, `and(a = x, b =
mask).result`, find their keys as an operator does, and give `(result, same)`
with the equation of 2.11. A shift owes `Shifts(b)`, and on a signed type
`Counts(b)`; `shift_right` gives `ShiftedRight`. An equation over `pattern` is
an atom of 3.1: what a program needs of it is a lemma.

**Floats.** On two operands of one float type, `+`, `-`, `*` and `/` are
`float_sum`, `float_difference`, `float_product` and `float_quotient` of
`floats.lus`, and `<`, `<=`, `==` and `!=` are `decide_before`,
`decide_before_or_same`, `decide_same` and `decide_not_same` (`>` and `>=`
swap the operands). The precision is found as a width is, and a float literal
takes the type of the other operand. None owes anything: each rounds and is
always defined (section 2.10), and an arithmetic operator leaves its `Gives`
fact. A comparison with a NaN is `.No`, and `!=` is `.Yes` there. `%` on a
float is a type error. `a * b + c` is two roundings; `fused_multiply_add` and
`square_root` are called by name.

**Addresses.** `a == b` on two `Pointer(T)` is `decide_address_equal` of
`memory.lus`, of `Equal(address(at = a), address(at = b))`, never of
`Equal(a, b)`: two addresses of two allocations are never equal (section
2.10). Two live cells with accesses in scope at parts that sum above 1 are
apart (section 4.6), so there equal numbers say the cells are one. `a != b` is
`decide_address_not_equal`. No other operator takes an address.

**Propositions.** Where a sort is expected, a comparison is a proposition and
nothing of it runs. Where the table of instances gives the operands an `Order`
(section 4.7), `a < b` is `Less(a, b)` and `a <= b` is `LessOrEqual(a, b)` at
that instance, elaborated to the definition the instance holds at that number;
`>` and `>=` swap the operands. `a == b` is `Equal(a, b)` and `a != b` is
`Not(Equal(a, b))`:

| Operands | `a < b` | `a <= b` | `a == b` |
|---|---|---|---|
| two integers of one type | `FixedIntegerLess(a, b)` | `FixedIntegerLessOrEqual(a, b)` | `Equal(a, b)` |
| two floats of one type | `Before(a, b)` | `BeforeOrSame(a, b)` | `Same(a, b)` |
| two `Natural` | `NaturalLess(a, b)` | `NaturalLessOrEqual(a, b)` | `Equal(a, b)` |
| two `Integer` | `IntegerLess(a, b)` | `IntegerLessOrEqual(a, b)` | `Equal(a, b)` |
| two parts | `PartLess(a, b)` | `PartLessOrEqual(a, b)` | `Equal(a, b)` |
| two addresses | none | none | `Equal(address(at = a), address(at = b))` |
| two values of any other type | none | none | `Equal(a, b)` |

The row of floats is IEEE 754: `0.0 == -0.0` holds where `Equal(0.0, -0.0)`
does not. At an integer type the propositions are those of the numbers (2.11),
and `Equal(a, b)` computes to the equality of the two numbers (section 1.5). An
order of a type that has none is LUS2001. The operand with a type of its own is
read first, and the other is checked against it.

**Propositions over numbers.** A proposition is over numbers where an operand
is a `Natural`, an `Integer` or an operator of arithmetic, or where the two
operands are words of two integer types. The operands then meet in `Integer`
where one is an `Integer` or a word of a signed type or of a sign not known,
and in `Natural` otherwise. A word is read by `natural` or `integer`, a
`Natural` beside an `Integer` by `.NonNegative`. With `count: u64` and `n:
Natural`, `count + 1 <= n` is `NaturalLessOrEqual(natural_sum(natural(count),
1), n)`. Two words of one type are compared as that type. A signed word where a
`Natural` is declared is a type error. `Part` meets no other number, and a
float is never read as a number.

Where nothing runs, arguments that meet in one binder whose type is still open
meet by the same rule, whichever comes first: the binder is solved from all of
them. In code that runs, two types stay a type error. In a proposition, an
operator of arithmetic whose leaves are all literals is a number at once:
`40 * 40 == 1600` is `Equal(natural_product(40, 40), 1600)`.

**Deciding a proposition.** `decide(P)` reads `P` where a sort is expected,
reads its head before each step of computing it, and calls the first row that
matches:

| Proposition | Call |
|---|---|
| `Equal(address(at = a), address(at = b))` of two `Pointer(T)` | `decide_address_equal` of `memory.lus` |
| `Not(Equal(address(at = a), address(at = b)))` | `decide_address_not_equal` of `memory.lus` |
| `FixedIntegerLess(a, b)`, `FixedIntegerLessOrEqual(a, b)` of two integers of one type | `decide_fixed_integer_less`, `decide_fixed_integer_less_or_equal` |
| `Equal(a, b)` of two integers of one type | `decide_fixed_integer_equal` |
| `Not(Equal(a, b))` of two integers of one type | `decide_fixed_integer_not_equal` |
| `Before(a, b)`, `BeforeOrSame(a, b)`, `Same(a, b)` of two floats of one type | `decide_before`, `decide_before_or_same`, `decide_same` |
| `Not(Same(a, b))` of two floats of one type | `decide_not_same` |
| `NaturalLess(a, b)`, `NaturalLessOrEqual(a, b)`, `Equal(a, b)` of two `Natural` | `decide_natural_less`, `decide_natural_less_or_equal`, `decide_natural_equal` of the prelude |
| `IntegerLess(a, b)`, `IntegerLessOrEqual(a, b)`, `Equal(a, b)` of two `Integer` | `decide_integer_less`, `decide_integer_less_or_equal`, `decide_integer_equal` of the prelude |
| `PartLess(a, b)`, `PartLessOrEqual(a, b)`, `Equal(a, b)` of two parts | `decide_part_less`, `decide_part_less_or_equal`, `decide_part_equal` of `memory.lus` |
| `Not(Q)` of any other `Q` of this table | `decide_not` of the prelude on the decision of `Q` |

Each entry is `function (a: T, b: T) -> Decision(…)`: an `external` of one
instruction at the machine's numbers and addresses, a ghost function by
recursion at `Natural`, `Integer` and `Part`. The value is the call, of type
`Decision(P)` with `P` as written. A proposition that reaches no entry is
LUS2001. A definition named `decide` in scope is called as it is.

For every `Q` of the table, the checker and the kernel read `Not(Not(Q))` in
scope as `Q`, so the `.No` of `a != b` and of `decide(Not(Q))` keeps its fact:
over the numbers 3.1 reads it so, and elsewhere
`decided_is_double_negation(d, twice, P = Q)` of the prelude decides the hole,
`d` the call of the row of `Q`. Conversion does not take `Not(Not(Q))` for `Q`.

**Numbers.** Where a `Natural` or an `Integer` is expected, the arithmetic
operators are `natural_sum`, `natural_difference`, `natural_product`,
`natural_quotient`, `natural_remainder`, or `integer_sum`,
`integer_difference`, `integer_product`, `integer_quotient`,
`integer_remainder`, of the prelude. They are erased: no value of `Natural` or
`Integer` is in the program. `-` on `Natural` owes `b <= a`, kept in the term
`natural_difference(a, b, fits)`, and `/` and `%` owe a divisor that is not
zero; nothing else is owed. Each computes as its total function,
`truncated_difference`, `natural_total_quotient`, `natural_total_remainder`,
`integer_total_quotient` or `integer_total_remainder`, which a program calls
by name where it means the total one.

A word where a `Natural` is expected is read by `natural`, and where an
`Integer` is by `integer`, wherever it stands: an operand, an argument, the
length of an `Array`, the count of `[v; n]`. With `capacity: u64`,
`Pointer(Array(T, capacity))` is `Pointer(Array(T, natural(capacity)))`. A
signed word where a `Natural` is expected is LUS2001.

**A name standing unapplied.** Where a function is expected, a name of a
function stands without its arguments: it is the lambda over the binders of the
expected type that calls it with every argument, its implicit binders found and
a binder of a trait of the table filled, so `Sorted(Less, items)` checks. Where
the table fills the instance at a number, the name is the definition it holds
there: `Accessible(Less, m)` with `m: Natural` is `Accessible(NaturalLess, m)`.
A proposition among the binders that nothing fills is LUS2001: `sum` at `u64`
owes `Fits` and `Under`, and is no function of two `u64`.

**The equation of an operator.** A tuple pattern on an operator of arithmetic
names its result and its equation: `(sum = s, same = e) = a + b;`. The result
is named `sum`, `difference`, `product`, `quotient` or `remainder`.
`minimum(a, b)` and `maximum(a, b)` of two integers of one type are
`fixed_integer_minimum` and `fixed_integer_maximum`, one instruction, with
`(minimum, same)` and `(maximum, same)`.

**Hoisting.** An operator, and a call that is no term (section 2.7), inside an
expression is bound, left to right, in front of the statement it stands in, to
a fresh name; its equation is a hypothesis of every later hole, and a program
names it only by a tuple pattern. `mid = lower + { upper - lower } / 2;` is:

```
t1 = upper - lower;                // e1: t1 == truncated_difference(upper, lower)
t2 = t1 / 2;                       // e2: t2 == natural_total_quotient(t1, 2)
mid = lower + t2;                  // e3: mid == lower + t2
```

- A block with no statement inside an expression only groups.
- The body of a function, a lambda, a branch or a loop is a block of its own:
  an operator in its last expression is bound inside it.
- In an erased position an operator is bound in front of a statement there,
  erased too. Where none stands, in a type or an erased argument, it is the
  call in place, and its equation is no hypothesis.
- A proposition and a function of a number are never bound: they stand where
  written, erased.

An operator of the machine in a position that runs, where no statement
stands to bind it in front, is LUS2016.

### 2.13 Tuple types

A tuple type is a list of binders in parentheses, one at least. It is how a
function gives back several things, a value, a fact about it and a token:
`(got: T, same: Equal(.Initialized(got), content), access: Access(at, content,
part = part))`.

- **Fields.** A later binder mentions an earlier one bare, and hides a name
  outside from that point on. There is no self name. Inside a type everything
  counts 0 (rule 1 of 1.3).
- **A result.** After `->` a parenthesized list is a tuple type, and a bare
  parameter name in it is a field of that name and type: `-> (got: T, read)`
  (section 2.5). A tuple type has a bare entry nowhere else.
- **Class.** A tuple type has the class its fields give (section 1.1), as a
  `type` with one constructor does, and never needs a tag. A mark at the head
  of a binder's type holds it at another class (section 1.2): `made: tracked
  (at: Pointer(T), access: Access(at, .Uninitialized))`.
- **Values** follow the rule of a call (section 2.3): a field is implicit if
  and only if it writes `= _` or `= e`. A value of a tuple type not of class
  `ghost` writes its fields by name, one of class `ghost` by position. A body
  that ends with no value leaves every field of its result out. A tuple value
  takes its type from the expected type where there is one.
- **Patterns** take the fields as section 2.6 says; `_` ignores a field.
- **A default** on a field is the default of a parameter (section 2.3).
- **Equality is structural**: the same types in the same order, with the same
  marks, up to the names of the fields. A default is no part of the type.
- **Not a resource.** Anyone can build a tuple; a resource is a `type` with a
  private constructor (section 4.1).
- **Layout.** The fields in the program, in order: `(got: u64, same: ...,
  access: ...)` is one register.
- **One field.** `(x: T)` has the layout of `x`, and is not `T`. `()` does not
  exist: a list of none is `Unit`.
- **A some-type** is a tuple type: the parameters left out, then the value in a
  field named `self` (section 2.3). Packing is building that tuple, and a path,
  a pattern or a constructor that reaches the value is a projection.

**A tuple with no type to take**, at an exit of a loop or a binding with no
type, makes its own from its fields, each `name = e` or a bare local. A field's
type is the type of its value, marked `ghost` where the value is a local held
at `ghost` and the type does not already say so. A later field's type that
names a local held bare by exactly one earlier field names that field: `(after
= now, access = a)` with `a: Access(room, now)` is `(after: ghost Array(u8, n),
access: Access(room, after))`. Nothing is guessed: where a later type names a
local held by two fields, or a value held as another expression, or where a
field is `_`, it is LUS2002 with the type written out, to declare.

**A loop's type**, with no expected type, is made by the first exit whose type
names nothing bound inside the loop; the loop is then read again against it.
When every exit names such a value, it is LUS2002 with the type the first one
makes, to declare.

**One entry.** A tuple pattern `(name)` or `(name = pattern)` binds that field
of a tuple of any length, the others left out (section 2.6); a field that does
not exist is LUS2011. A tuple value of one entry is `(name = e)`, or `(name)`
where a tuple type with a field `name` is expected. Any other `(e)` in a value
is the grouping error of section 2.1, reported under LUS0001. A tuple type
where a value is expected is LUS2023, and a tuple value where a type is
expected, `(u64, u64)`, is LUS2036, as is a bare entry of a result that names
no parameter.

A tuple pattern on a module takes names from it (section 2.9).

### 2.14 `loop`

```
loop (lower: u64 = 0, upper = count, upper_ok: upper <= length(items)) {
    .Yes = lower < upper else {
        .No { .None }
    };
    mid = lower + { upper - lower } / 2;
    ...
    match ord.less(a = key, b = probe) {
        .Yes { self(lower, upper = mid) }
        .No { self(lower = mid + 1, upper) }
    }
}
```

A `loop` is a function called where it is written. Its parameters are the
state; a call to `self`, the innermost `loop` or `function`, is the back edge.
The optional name after `loop` is a label (section 2.2).

- **State.** Each state is held at the class of its type and takes a mark
  (sections 1.1, 1.2); the list is a telescope, and the types together are the
  invariant. A state is `name` (`name = name`), `name: T`, `name = e` or `name:
  T = e`. `name: T` with no variable of that name is found by the checker at
  the entry and at every `self` where it is `ghost` (an invariant), and by the
  search where it is `tracked` (section 4.6); a `linear` or `free` one always
  has a start value. In a start value the earlier states are in scope, and the
  state's own name is the outer one.
- **Types left out.** A state started by a literal takes its type from the
  body, as a literal does (section 2.3). A type left out that turns out too
  narrow is a type error at the first call that does not fit.
- **Continue and exit.** `self` gives every state a new value and jumps to the
  top: `linear` and `free` states are written by name, `tracked` and `ghost`
  ones are found or written (section 2.3). Any other value in tail position
  leaves the loop as its
  value. There is no `break` or `continue`: a binding with exits (section 2.7)
  leaves early.
- **The result** is the expected type, the same at every turn; with none it is
  an unknown made outside the loop (section 2.6). Where no value is expected
  the loop is a statement. A loop with no exit has any type and agrees with
  any tokens, as a `match` with no branch does. An exit whose value holds an
  `Exited` gives nothing beside it (section 2.6).
- **Tail position.** `self` and a loop's label are called in tail position only
  (LUS5002), and are no values. The tail positions of a block are its last
  expression, or last statement where it has no value, the branches after
  `else` of its bindings with exits, and those of a last `match`, block or
  `loop`. An argument and the body of a lambda are not. Nothing runs after
  such a call (section 2.10), so it is a real tail call.
- **Nested loops.** A loop that is the last statement of another's body may
  call the outer label in its tail positions: an exit for the inner loop, and a
  `self` of the outer one.
- **Capture.** The body captures the variables of the scope held at `free` or
  `ghost`, and the tokens in scope; what is used once is a state. A captured
  token has at every `self` and every exit the type it had at the entry, but
  where the value of the loop takes it as a `tracked` field, or several where
  it is split by part (section 4.6); every exit takes the same ones. A token the
  body leaves with another type is LUS4023, "carry it as a state": a token
  that changes is a `tracked` state.
- **Effects.** The `Host` of a body that does an effect is a state, with what
  the turns did before it: `ran: List(Event) = .Nil, host: Host(append(ran,
  done))`, `ran` found at each `self`. A loop that carries the `Host` and is not
  the end of its body gives it back beside its value at every exit.
- **Writes.** A write through an address, or `mutable x = e;` on a local with
  an address from outside (section 2.10), changes an access, which is then a
  state. `mutable x = e;` on any other local from outside is LUS4023 too: the
  value that changes is a state.
- **Locals of the body** are new at every turn; the cell of one with an
  address ends at the `}` of the body, before the `self` (section 2.10).

An array filled by a loop carries the access to it as a state:

```lus
fill = function (n: Natural = _, buffer: Pointer(Array(u64, n)), access: Access(buffer, [.Uninitialized; n]) = _,
                 count: u64, same: count == n = _, value: u64)
    -> (access: Access(buffer, [value; n])) {
    loop (
        i: u64 = 0,
        i_ok: i <= n,
        access: Access(buffer, append([Content.Initialized(value); i], [.Uninitialized; truncated_difference(n, i)])),
    ) {
        .Yes = i < count else {
            .No {
                full = filled_prefix_without_spare_is_full(value, i, _, _, n = n, spare = truncated_difference(n, i));
                (access)
            }
        };
        mutable buffer[i] = value;
        next = i + 1;
        step = writing_next_cell_grows_filled_prefix(value, next, _, _, k = i, spare = truncated_difference(n, i), rest = truncated_difference(n, next));
        self(i = next)                 // `access` is found, with the content `step` names
    }
};
```

**How it ends.** A `loop` marked `unbounded` owes nothing. A `function` with a
body, or a `loop`, that calls itself is accepted by the first that holds:

1. **Structural.** The first parameter, in order, to which every self call
   passes a piece (section 2.8). `fuel.below(p)` is a piece of `fuel:
   Accessible(less, x)`.
2. **Inferred measure.** The first of these that goes down at every self call:
   `truncated_difference(natural(b), natural(a))` for each test `a < b` with a
   side that leaves; `natural(x)` for each state or parameter of an unsigned
   type; `x` for each `Natural` one; `length(x)` for each `List` one; `nodes(x)`
   for each one of another inductive type, the number of its constructors. Else
   an order of them, the first counting most, where at each call one goes down
   and each before it stays the same by computation. Which one is found changes
   nothing. A candidate that a limit of the checker kept undecided is not ruled
   out: where none goes down and one stopped at a limit, the error is its
   LUS9002. In a cycle of forward-declared functions, each has its candidates
   and its place in the cycle as one more, and the order goes down at every
   call inside the cycle; a cycle with none writes its fuel (LUS5001).
3. **Error.** LUS5005, "cannot prove that it ends": what was tried, the
   counterexample of the best candidate, and the two ways out, a written
   `fuel` or `unbounded`.

A written fuel is a state or a parameter that starts at
`every_natural_is_accessible(n = measure)` and that every `self` writes:

```
loop (node, rest, fuel = every_natural_is_accessible(n = length(rest))) {
    ...
    self(node = next, rest = tail, fuel = fuel.below(shorter(tail)))
}
```

**`unbounded`**, after the state list of a `loop`, has no measure. The loop may
still leave, and the definition around it may not end (section 2.8).

**The translation.** `loop (x1: T1 = e1, ..., xn: Tn = en) { body }` is the
function

```
function (x1: T1, ..., xn: Tn, fuel: Accessible(NaturalLess, m)) -> R {
    body
}
```

applied to the start values and `every_natural_is_accessible()`, with `m` the
measure, `R` the result, and every `self(a1, ..., an)` written `self(a1, ...,
an, fuel = fuel.below(_))`.

- An order of measures is one measure over nested pairs, `Lexicographic` at
  each (section 2.8); its first fuel is `lexicographic_accessible` of the first
  fuels, with `natural_first_pairs_are_accessible` for an inner order.
- In a cycle, each member `name` has a function with fuel, `name#fuel`, which
  the members call one another's with `fuel.below(_)`.
- The body takes the fuel apart first, `.Accessible(below) = fuel;`, so a call
  computes only on a fuel that is a constructor (section 2.8).
- A `function` whose measure was found is the same, on an inner function the
  declared one calls with `every_natural_is_accessible()`.
- An `unbounded` loop is the same without `fuel`: the one recursion the core
  takes on trust.
- A captured token is one more parameter; one the value takes is a field of
  `R`, and any other is given back beside `R`.

### 2.15 Constants and keys

`constant e` says the checker computes `e`. `constant T`, with `T` a type, is
the type of a `T` the checker computed. A key, `name: constant T`, is given
such a value at every call, and the definition is compiled once per value. A
function whose result is `constant U` runs in the checker at every call.
`ghost` is another thing: it says what is not in the program (section 1.1).

**Grammar.** `constant` is a prefix of an expression, last in the order of
prefixes, tighter than an operator and looser than an application (section
2.1): `constant { f(x) + y }` covers the sum. Before a type it is the type of
its computed values, and before any other expression it computes it. `constant
Type` is `Type`. The type `constant T` stands only at the head of the type of a
binder, where it makes a key or, in a function the checker runs, a binder of
that function, and at the head of a result, where it makes a function the
checker runs; anywhere else it is LUS2018.

**One modality.** `constant e` has the type `constant T` when `e` has the type
`T`, and a value form of `T` fits `constant T` too. A value of `constant T`
stands wherever a `T` is expected, as its value form. A `T` stands where a
`constant T` is expected only where the checker computes it: a term that
mentions a variable of the program there is LUS2030. `constant` on a term the
checker already computes, a value form or a term of class `ghost`, changes
nothing.

**Value forms.** A **value form** is a literal, a float literal or `from_bits`
of an integer literal (section 2.11), a vector constant (below), a string, a
constructor or a tuple applied to value forms with its erased fields dropped,
an array literal of value forms (the one value form of an `Array(T, n)`,
section 2.10), a lambda (it captures erased variables only, section 2.5), the
name of a function, a type, a declared value in the program, the name of a cell
of static memory, `.pointer` of a constant, or the address of a field or of an
element at a closed index inside one of those three: a symbol and a constant
offset, which the linker resolves. A closed index is a number the checker
knows inside the array; the address is then `at_cell(table.pointer, 3)` itself,
and nothing runs.

A vector literal whose items are all closed is a vector constant: its value
form is the term `splat(sign, width, lanes, x).v` and `insert(..., v, i, x,
inside).result` of integer literals, to which a literal of closed items
computes, and which code that runs receives as one constant vector. A literal
with an item that is not closed is calls of `splat` and `insert` that run
(section 2.10).

Two lambdas made from one lambda of the source are one value when what they
captured is one; their bodies are not compared. So a call of a function the
checker runs, at value forms, whose value holds a lambda whose body runs an
action, is its own value form.

**What is closed.** A term is **closed** when it mentions no variable of the
program: a parameter, a loop state, or a name bound by a binding or a pattern,
held at `linear` or `free`. A variable held at `ghost` is none, nor a top-level
name, nor a key or another binder of type `constant T`, nor a binder the type of
its function calls through (rule 6 of 1.3). A term that mentions a token is not
closed. A binding is transparent (section 2.7), so a name bound to a closed term
is closed; a name bound to a call that is no term is a new value, and not
closed. A block is read once, in order, with the names so.

**Computing.** `constant e` normalizes `e`, and its value is the normal form,
which has to be a value form. An array literal is a value form of the array
type when its length is that of the type, by computation or by a cast of 3.4.
Otherwise it is LUS2029, naming the head that stopped it: "stuck at `input`, a
parameter", "stuck at `puts`, an external with no equation", "stuck at `spin`,
which may not end", "stuck at `fixed_integer_sum`, whose result does not fit".
That is the one error: the hole of the operation is not reported beside it.

Evaluation is bounded, a limit of the compiler and not of the language
(LUS9005, naming the limit): 10,000,000 steps, 2,000 calls nested that are not
in tail position, a depth of 10,000, and 2^24 cells and elements in the
checker's memory (below). The checker and the kernel that checks it again
(LUS7001) count the same steps. A step is a call of a function, a loop, a
global unfolded, a `match` that takes a branch, a projection; a call of an
`external` with an equation; each cell an array literal builds or a read, a
write or `move_array` moves; and a cell of a local made or ended. Building a
value, binding it, reading a variable and a call of a tracked function are no
steps. A call that is no term runs where it is written, in the order of its
block, whatever its binder.

**In code that runs** a value of `constant T` is materialized as its value
form: at class `free`, an immediate at each mention, a function its code
address, and a table copied at each mention (its address, `table.pointer`,
reads it in place); at class `linear`, a fresh value at each mention, always a
constructor with no token inside; at class `ghost`, nothing, but a type stuck
on it has a layout and a `match` on it is decided. A materialized value holds
no token and no address of the checker's memory (LUS2035): an empty `Stack`
holds the `.Nil` of `Holds` (`chain.lus`) and is no constant.

**The address of a constant.** A constant is a top-level definition that is a
value in the program, a key, or a local of type `constant T`. `.pointer` of it
is the address of its value in read-only static data, a value form that makes
no cell in the frame, with the fact `Frozen(table.pointer,
.Initialized(table))` (section 4.6). Two constants with equal values may share
an address. The address of a field, or of an element at a closed index, is made
with the same `Frozen`, and so is each mention of a top-level definition whose
value is such an address. An element `table[i]` is read in place, through that
`Frozen`, owing `NaturalLess(natural(i), n)`.

`constant Pointer(T)` is an address the checker knows, a symbol and a constant
offset: only static memory has one. As a value form it may stand in a constant
or a cell of static memory, `places: Array(Pointer(u64), 2) = [counter,
table[3].pointer];`. An address loaded from such a table when the program runs
is a new value with no `Frozen`: the program carries the `Frozen` of each entry
as a fact beside the table. The name of a cell of static memory, or of a
declared value of type `Pointer(T)`, is the address; `.pointer` of it is the
address of a word of static data holding that address.

**A closed computation** is a maximal subterm of code that runs, of class
`linear` or `free` in a position that runs, that is closed and is no value form,
no call that reaches an `external` with no equation or a definition that may
not end, and no call that is no term. It runs where it stands, as any call
does, unless written under `constant`.

**Keys.** A binder `name: constant T` of a function that runs is a **key**,
written at a call as any binder is (section 2.3).

- At a call that is compiled, a counted callee in a position that runs outside
  the body of a function the checker runs, its argument is computed as
  `constant` computes; stuck, it is LUS2029, and mentioning a variable of the
  caller it is LUS2030: "`n` is a key: give it a constant", listing the
  instances in scope for an instance. At the call a key is erased.
- At a call that is not compiled, its argument is an erased argument as any
  other, neither computed nor asked to be closed.
- Inside the body a key is a closed value of its type, an immediate, and a
  call through it is a term (rule 6 of 1.3). So a code address given to a key,
  as the key, a field of a record or an element of a tuple, at a place whose
  type takes and gives nothing used once, is no action: otherwise LUS4021, "the
  key `j` is given an action that its type does not show". A place whose type
  takes or gives a value used once, as `allocate` in `A: constant Allocator`,
  holds any; so does a place of class `ghost`.

The definition is compiled once per value of its keys and its `Type` binders.
A `match` on a key compiles to the branch taken. A `constant`, or a key's
argument, stuck only at keys of the definition is computed in each copy, and is
LUS2029 at a copy where it stays stuck. A type stuck on a key has a layout. `T:
Type` and a binder of a family of types are keys without the word. An instance
of a trait, `ord: constant Ord(T)`, is a key whose fields are code addresses,
so every call through it is direct (section 4.7). A default on a key is
allowed, and `ghost` on a key changes nothing.

**What is chosen at compile time belongs to a definition.** A key, a result
`constant U`, and a `Type` binder or binder of a family of types of a function
that runs are chosen where a definition is compiled:

- They stand among the binders of a definition at the top level or of a
  declared function, or on its result; on a lambda or on a function a
  definition gives back they are LUS2018.
- The type of a key names no binder that runs and is not chosen at compile
  time (LUS2018); an erased binder may be named.
- A local function that runs, that a block binds by name, may have them: it is
  a definition at the top level, made where the block binds it, whose first
  binders are the locals of the scope it names (a key stays a key, any other
  becomes an erased binder). Its name stands only as a callee (LUS2018). Where
  nothing runs, it is never compiled and no error.
- The function the checker makes of a body whose measure it infers (sections
  2.8 and 2.14) is that definition again, passing its binders on unchanged
  (LUS6004).
- A function type with a key or a `Type` binder has no value in the program:
  a value of it is held at `ghost`, or is a key or a field of a key. A binder or
  result in the program of a type that holds one, at any depth, is LUS2018.

A definition has one body per value of its keys reached from `main`. Inside a
cycle of forward declarations, an argument of an instance binder (a key, a
`Type` binder, a binder of a family of types) at a call of the cycle is the
caller's very binder, or mentions none, or grows from those it mentions; one
that grows from another may not reach it again through the cycle (LUS6004).
`f(n = n + 1)` and `f(T = Pair(T))` are refused; `f(A = B, B = A)` and `f(n =
3)` are not. A variable the body binds counts by what it is bound to. A
function the checker runs has no key, so its calls choose nothing.

```
scan = function (input: u64, n: constant u64) -> u64 {
    step = constant crc_step(crc = 255);   // an immediate
    next = crc_step(crc = input);       // runs
    bad = constant crc_step(crc = input);  // error: stuck at input (LUS2029)
    ...
};

scan(input = x, n = 8);                 // scan compiled for n = 8
```

**Constants that change.** A local of type `constant T` has no cell in code
that runs. `mutable n = e;` writes it in the checker, with `e` closed, on a
path the checker decides: not in a branch of a `match` on a value of the
program, nor in the body of a loop that runs (LUS2034). A key is written the
same way.

**The checker's memory.** Under `constant`, and in a function the checker
runs, code runs as the program would, with memory of the checker's own: cells,
addresses and tokens, at the layouts of the target (section 5).

- The allocators of `memory.lus`, the read and the write, `move_array`, `index`
  and `slice` have equations there, so an allocator written in Luminus runs
  there unchanged. `memory.checker_heap` gives the `Heap` of the checker's
  `malloc`, and `memory.close_checker_heap` takes it back (section 4.2).
- An allocation never fails: past the bound of the memory the evaluation is cut
  short (LUS9005). A cell ends where the program ends it.
- An `external` with no equation is stuck there, and so is `address` or
  `expose` of an address of the checker's memory. Such an address, and its
  token, stand only in what the checker runs (LUS2035).
- A cell holds a value until a view at another type reads it. `retype` is the
  same place at the other type. `bytes_of` turns it into `to_bytes` of its
  value (section 3.5), the value kept while no byte is written; an address is
  its eight pieces, `piece(at, k)`. A read through a view reads the bytes back
  by the layout of its type (section 5): an integer from numbers, lowest first;
  an address from the eight pieces of one address; a type with a tag or a niche
  by its number; a field or an element of a view, by the range of bytes its
  layout gives. A write through a view puts the bytes of the value in place,
  and a write at the type of the place puts a value there again. A byte that
  holds nothing where one is read, a piece where a number is read, a code
  address and a type with no layout are stuck. `number(n)` of a literal is a
  value form there, and `value(number(n))` is `n`.
  `freeze_bytes` gives the numbers of bytes that are numbers, an undefined byte
  becoming a number the checker does not know.

**Functions the checker runs.** A function whose result type is `constant U`
runs in the checker at every call, with its memory. Each of its binders of
class `linear` or `free` is a `constant`, written or not, and no key: the
function is not compiled per value. Its body is no code that runs. A call
stands on a path the checker decides (LUS2034), and its result is materialized
where code that runs uses it:

```
crc_table = function (poly: constant u64) -> constant Array(u64, 256) { ... };

table = crc_table(poly = 3988292384);   // runs in the checker: a constant
entry = table.pointer;                  // the address of the table in static data
```

Such a function is a definition at the top level, a declared function, or a
local function a block binds by name; a local one names no local of the scope
(LUS2018) and is decided at its end. A function whose result is a type is the
checker's already (section 2.5).

**`memory.static`** is a function the checker runs. `memory.static(T = A, value
= e)` makes a cell of static memory that holds `e`, a `constant A`, when the
program starts, and gives its address, a `constant Pointer(A)`. It stands only
as the whole value of a definition at the top level (section 2.2), each a cell
of its own; anywhere else, called or not, it is LUS2029, "stuck at `static`".
Section 4.2 says where the access is in scope.

**The top level** follows this section with no variable of the program in
scope (section 2.2).

**What the checker evaluates.**

- The externals of `fixed_integers.lus` that compute reduce on literals to the
  value their equation names, with `.Reflexivity` for it: `4000 + 96` is
  `4096`, `3 < 4` is `.Yes`, a checked form `.Ok` or `.Error` with the
  refutation, `checked_convert` `.Some` or `.None`. The `natural` of the sum of
  two literals and the literal of the sum are then equal by computation.
- The externals of `floats.lus` on float literals, and `from_integer` on an
  integer literal, reduce the same way; a float they give is the float literal
  of its bits, and `bits_of` of a float literal is its bits. A test of floats on
  literals gives `.Yes` or `.No` with the proof decided from the bits, by
  `class_of`, `sign_bit` and `order_key`, which the kernel decides again.
- The allocators, read, write, `move_array`, `index`, `slice`, the cell of a
  local and a constructor started in a cell run in the checker's memory.
- Any other declared function has no equation and never reduces, nor does a
  definition that may not end (section 2.8): a `constant` that reaches either
  is stuck, and a closed call of it runs. Whether a call reduces is read off
  signatures.
- Everything else reduces as erased code does.
- A `match` on a proof of a `ghost` type of one constructor takes its branch
  whether the proof reduces or not (rule 5 of 1.3), so a loop turns as its test
  says, never as its fuel unfolds.

`constant` is not looked at in a type or a proof, and a mention of a `constant`
value where code runs does not make a definition erased (section 1.2).

## 3. Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from:

- library lemmas: total definitions, checked like any other code;
- a decision that runs: a function returning `Decision(P)`, whose `.Yes` brings
  an erased proof of `P` into scope and whose `.No` an erased refutation; in the
  program `Decision` is one tag;
- a `match`: the refinement and the hypothesis of each branch (section 2.6);
- a declaration whose type is a proposition, an assumption about the machine.
  These, the facts declared functions give, and `choice` of the classical
  module where a program imports it (section 3.9), are the only unproved
  statements in a program;
- a hole `_`, for what the checker decides: linear arithmetic over the integers
  and over parts, `Empty` and `Full` (3.1), equalities (3.2), `NoSize` (3.3),
  `Valid` (3.5), the depth of a type (3.6), `Splits` (3.7), `Objective` (3.8),
  `NoMask` (4.8), and a function type to one of those, decided under its
  parameters as hypotheses: the hole is `function (h) { _ }`. A function type
  to `Empty`, `Not(P)` or a name that computes to one, is decided as it stands.

**The `decided` term.** In the core a hole the checker decided is a `decided`
term: a goal, a list of hypotheses and the evidence. It holds what the evidence
reads and nothing else of the scope.

- **The hypotheses** are those the evidence reads, in the order 3.1 gives them:
  for a certificate of 3.1, those that stated a fact or a difference one of its
  steps names; for several certificates or a depth (3.6), those any names, each
  certificate being of its goal under the whole list; for a judgment read off a
  type (3.5, 3.7, 3.8, `NoMask`), the facts of its form in scope.
- A fact of the form of `NoSize`, `Splits`, `Objective` or `NoMask` is `J(X)` or
  a function type that ends in one: `each: function (n: Natural) ->
  Splits(F(n))` says `Splits(F(k))` for every `k`. It holds at a part of the
  asked type that its result matches, the parameters as unknowns, where the
  instance converts to the part. Every part is asked, the type itself first,
  and a fact that holds at a part decides it before the rules look at it.
- **The evidence** is a certificate of 3.1, a reading of a type, or a term: a
  proof with the lemmas of the library over the goal's own terms, typed against
  the goal.
- **The locals.** The term is closed: its goal is a function type over the
  locals that the goal, a hypothesis it holds, or the type of one of these
  mentions (computed), in the order of the scope, and it stands applied to
  them. A local a branch defined is read as its definition, and a proof bound
  in a block as its value under its declared type, `let h: P = v; h`. A hole
  that mentions no local is the term alone; where its goal is a function type
  and the evidence a certificate, the goal is `function () -> G`.
- **Who checks it** checks it once, over the binders of its goal: the type of
  each hypothesis, then the evidence against them. Being closed, it proves its
  goal wherever it stands applied, to the locals of its site or what a
  substitution made of them; evidence that needs what the site defines is read
  with those definitions. Where the second reading passes the budget of the
  compiler, the term keeps the first certificate with every hypothesis it was
  read from.

A proof beside a value is a tuple with a `ghost` field, `(got: T, same:
Equal(got, stored))`, which erases to the value. Transport is `cast`: `match
equal { .Reflexivity { value } }` on an erased `Equal` (rule 5 of 1.3),
compiling to `value`.

### 3.1 Decided arithmetic

**Goals.** A hole in an erased position (section 2.3) whose expected type is
one of these is decided by the checker: `mid_ok: mid < length(items) = _;`.

- `Equal`, `NaturalLessOrEqual` and `NaturalLess` over `Natural`, the same over
  `Integer` with its orders, and `Equal`, `PartLessOrEqual` and `PartLess` over
  `Part`;
- `Empty`;
- `Not(P)`: the goal is `Empty`, and `P` a hypothesis read after every other;
- a `Lexicographic` over these (section 2.8), decided as its two cases: a term
  `.LexicographicFirst` or `.LexicographicSecond` of the decided holes;
- `Full(content)` (below).

A proposition is read by its head as written, before it is computed: the call
of an order is a goal form, not its body. `NaturalLess(a, b)` is read as
`NaturalLessOrEqual(.Successor(a), b)`. Only where the head is no goal form is
it computed, one call at a time, until the head is one. `Less` and
`LessOrEqual` at `Natural`, `Integer` or `Part`, whose instance is not filled
yet, are that number's order. A goal that is no goal form and computes to
`Unit` holds by `.Unit`. A goal its procedure does not prove holds where a
hypothesis computes to `Empty`, by the `match` with no branch on it. So `0 < 1`
is decided as an order, and `4 < 4` fails as `4 < 4`.

**Terms.** The procedure reads terms over unknowns of two sorts (**The
problem**, below).

- Interpreted over `Natural`: literals, `.Zero`, `.Successor`, `natural_sum`,
  `truncated_difference`, `half`, `natural_product`, `natural_total_quotient`
  and `natural_total_remainder` by a literal, `natural_minimum`,
  `natural_maximum`, and `natural_difference(a, b, fits)`, which is `a - b`
  with the fact `a - b >= 0` stated where it is read.
- Interpreted over `Integer`: its literals, `.NonNegative(n)` (the term of `n`),
  `.Negative(p)` (`-1` less the term of `p`), `signed_difference`,
  `integer_negation`, `integer_sum`, `integer_difference`, `integer_product`,
  `integer_minimum`, `integer_maximum`, and `integer_total_quotient`,
  `integer_total_remainder`, `floored_quotient` and `modulo` by a literal.
  `magnitude(x)` is an atom; `magnitude_same` of the prelude gives its value
  where `x` is not below zero.
- `natural_operation` and `integer_operation` at a closed `operation` are the
  function it names.
- A term that computes to a closed number is that number: `power_of_two(3)`,
  `natural_total_quotient(7, 2)`, `natural(5)`, and a name a binding or a
  pattern made a number. The rules by a literal and by zero are for a call whose
  other argument is not closed.
- A product by a literal is the other term times the literal. By zero,
  `natural_total_quotient(a, 0)` and `integer_total_quotient(x, 0)` are `0` and
  do not read `a`, the remainders are their first argument, and
  `floored_quotient(x, 0)` and `modulo(x, 0)` are `0` and `x` where `x` is not
  below zero and `-1` and `0` where it is, two guarded facts each.
- `size(T)` and `align(T)` at a closed `T`, one that names no local as written,
  are the numbers the layouts of section 5 give, and atoms otherwise.
  `size(Array(T, n))` is `size(T)` times the term of `n`, a product (below)
  where neither is closed.
- Over `Part`, a term that computes to a spelling over closed numbers is that
  fraction, and `part_sum`, `part_half` and `part_product` are interpreted.
  Over `Rational`, `.Zero`, `.Positive(p)`, `.Negative(p)`, `rational_sum`,
  `rational_difference`, `rational_negation` and `rational_product` are, and
  `RationalLessOrEqual` and `RationalLess` are goal forms; an atom of type
  `Rational` is an unknown of the rational sort of either sign.

A call of a function named here is read by its rule, whatever its body. Any
other call is read through its definition where conversion reduces it, one step
at a time, each result read again by its head; where it is stuck it is an
**atom**, the call as written, whose arguments are not read: `natural(count)`,
`length(items)`, a stuck `match`. `bitwise` is never computed while one of its
numbers is not closed, and is unfolded only where conversion compares it with
a term of another head. Two atoms of one type are one unknown when they
convert, and so are two calls of one interpreted function on arguments that
convert.

**Hypotheses.** The hypotheses of a hole are:

- every erased variable in scope whose type has a goal form, and every such
  field a pattern matched with `_` or left out (section 2.6);
- the erased fields of a record, a tuple or a type of one constructor in scope
  (section 2.10);
- the equations operators leave (section 2.12) and the fact a statement `e;`
  leaves (section 2.7);
- the facts the checker states of the tokens in scope (section 4.6);
- the hypotheses of each branch, `Equal(e, .C(fields))` and the index
  equations unification left open (section 2.6), except an
  `Equal(.C(fields), .C(fields))` where the body already has the scrutinee as
  the constructor;
- the equations of the steps of the contents (below): `Equal(read, normal)`
  for each `content_at` and `length` that a step brings to another term, in the
  order the steps found them, the goal first;
- the hypotheses the checker makes (below).

Every hypothesis in scope is read; a hole sets no bound on them. The limits of
the compiler, how deep a path of records is read and how deep a value is
computed, never answer that a goal does not hold: a goal not proved where a
limit bit is LUS9002, with no counterexample (section 8).

**Hypotheses the checker makes.** An `Equal` or a `Not(Equal)` between terms
that are not numbers states no fact. What they say of numbers is stated by
hypotheses the checker makes, each with its proof, in two groups:

1. Of two values `a` and `b` of an integer type, read by `natural` on an
   unsigned type and by `integer` on a signed one, in the order of the scope:
   `Not(Equal(a, b))` gives `Not(Equal(natural(a), natural(b)))`, resting on
   `integer_injective`; `Not(Not(Equal(a, b)))` gives `Equal(natural(a),
   natural(b))`, by `not_differing_unsigned_are_equal_naturals` or
   `not_differing_values_are_equal_integers`; `Equal(a, b)` with exactly one
   side a literal gives the same, by `congruence`.
2. The problem is read once with what comes before. Then, of the atoms of that
   reading of type `Natural` or `Integer`:
   - each two that the closure of 3.2 proves equal from the `Equal` hypotheses
     give `Equal(s, t)`, `s` the atom of the lower number, in the order of `s`
     then `t`;
   - each that the closure, read modulo evaluation, proves equal to a closed
     value gives `Equal(atom, k)`, `k` the first such value: a call whose
     arguments are proved equal to terms with a constructor or a literal is
     equal to the call on those, and to its value where that computes, so with
     `Equal(p.items, [1, 2, 3, 4])` in scope, `Equal(length(p.items), 4)` is
     one;
   - last, each call read by a literal (a product, a quotient, a remainder) of
     which the closure proves one argument equal to a closed number gives
     `Equal(atom, call)` with that number in its place.

   The problem is read again with these, and that is the problem.

A made hypothesis is a term under the names in scope at the hole, the
parameters of a hole of function type among them and the `P` of `Not(P)` not.

**Built in.** For each atom `natural(x)` the checker states
`unsigned_value_is_below_power_of_two(x)`; for each `integer(x)` of a signed
type, `integer_range_low(x)` and `integer_range_high(x)`; for each
`integer(x)` of an unsigned type, `integer_natural(x)`. A width that is not
closed leaves `power_of_two(bits(width))` an atom.

**When.** A hole whose expected type holds no unknown where it stands is
decided there, under the hypotheses there; any other is decided last, after
unification. The length proof a list given for an array carries (section 2.10)
is decided where it stands. A `_` whose type waits on an unknown is a decided
hole at the end of its definition when its type is then a goal, and is erased.
A goal the search for a token asks is decided where its statement stands
(section 4.6); a hole of the program it needs is decided then, under the
hypotheses where that hole stands. The measure a recursion is still searching
holds no hole back (section 2.14). A hole in a `type` written in a block is
decided at the end of that `type`.

**`Empty`** has no atoms: what is decided is that the hypotheses contradict
each other. `absurd()` asks it (section 2.6).

**Outcomes.** The integer sort is linear integer arithmetic with division by a
constant, the rational sort linear arithmetic over the rationals; both are
decidable, and the procedure is complete on both. Without a product the goal
holds, or the error is a counterexample, numbers for the atoms that satisfy
the hypotheses and break the goal (LUS3001). With a product there is a third
outcome, not decided (LUS3008). A goal outside the fragment, a fact about
`List`, is proved by a lemma. The procedure always ends; each
`truncated_difference`, minimum, maximum or difference in play may be two
cases, so the repair for a slow goal is a lemma. The compiler's budget of
work, 100,000,000 facts read over the integers or 10,000,000 over the
rationals, is a limit of the compiler (LUS9003), and says nothing of the
program. Atoms are opaque: with `Equal(items, .Prepend(item, tail))` in scope
a counterexample may give `length(items)` and `length(tail)` numbers no list
has, and the missing fact is a lemma. The error names each hypothesis it read,
or where it comes from.

**The certificate.** The procedure builds no term of `NaturalLessOrEqual`, since
closed values are binary. It builds a **certificate**, a refutation of the
hypotheses and the negated goal (of the hypotheses alone for `Empty`), checked
by multiplying and adding big integers and exact fractions: that is the trusted
part. The certificate says what each hypothesis it uses and the goal read as,
and whoever checks it reads each of them so again. Its format is the
compiler's.

**The problem.** An unknown of the integer sort stands for a natural number
and carries `x >= 0`; one of the rational sort stands for a rational and
carries nothing. A `Part` atom is of the rational sort, and every `Part` atom
and product of parts is stated above zero. A term is a constant and a
coefficient for each unknown; over the integer sort both are whole.

- A **fact** `t` means `t >= 0`, or `t > 0` where it is strict; it names
  unknowns of one sort, and a strict one none of the integer sort. Over
  `Natural` and `Integer`, `a <= b` is `b - a >= 0`, `a < b` is `b - a - 1 >=
  0`, their negations `a - b - 1 >= 0` and `a - b >= 0`, and `Equal(a, b)` the
  two facts `a - b >= 0` and `b - a >= 0`. `Not(Not(P))` is read as `P`.
- A fact over parts is multiplied by the least common multiple of its
  denominators, and by nothing else: `PartLessOrEqual(p, 1/2)` is `1 - 2p >=
  0`, `PartLess(part_half(p), q)` is `2q - p > 0`.
- A **difference** `t` means `t != 0`, in either sort: `Not(Equal(a, b))` is `a
  - b`.
- A **guarded fact**, over integers only, is guards and terms: where every
  guard is at least zero, every term is. `truncated_difference(a, b)` is an
  unknown `d`, `a - b` where `a >= b` and `0` where `a < b`.
  `natural_minimum(a, b)` is an unknown `m`, `a` where `b - a >= 0` and `b`
  where `a - b - 1 >= 0`, and the maximum the other way; so for the integer
  ones. `half(n)` is an unknown `h` with `2h <= n <= 2h + 1`.
- A hypothesis `function (g1: G1, .., gk: Gk) -> R`, with one parameter or
  more, each `G` and `R` an order or an `Equal` over `Natural` or `Integer` that
  says nothing of a parameter, is a guarded fact: the facts of the `G`s are the
  guards, those of `R` the terms. A function type to `Empty` is a negation, and
  any other states nothing.
- An atom of type `Integer` is two unknowns `u` and `v` of the integer sort,
  its term `u - v`; an atom of type `Natural` is never the same unknown.
- A **quotient** by a literal `k` above zero is an unknown `q` with `a - k*q >=
  0` and `k*q - a + k - 1 >= 0`, the remainder `a - k*q`; a quotient and a
  remainder of the same `a` and `k` share `q`. By a term `n` that is no literal
  it is guarded: under `n - 1` the same with `n*q`, under `-n`, `-q >= 0`.
  `floored_quotient(x, m)` has `q = u - v` and the same facts, `modulo` being
  `x - m*q`. `integer_total_quotient(x, k)`, `n` the distance of `k` from
  zero, has `q = u - v` rounded down where `x >= 0` and up where `x < 0`, two
  guarded facts, its term `q` or `-q` by the sign of `k`, the remainder `x -
  n*q`; `k` and `-k` share `q`. A quotient of one kind is never another's
  unknown: `natural_total_quotient(a, 2)` is not `half(a)`.
- A **product** of two terms neither of which is a literal is multiplied out
  into monomials, each of two unknowns or more an unknown of its own, the same
  for the same factors in any order.

**The facts of products.** Where the values found break the goal and give a
product of the integer sort a value other than the product of its factors, the
checker states once more, and decides again: each fact and each guard that
names a product or a factor, times each proper divisor of the product; for
each `x * y`, each bound of `x` times each bound of `y` (a bound being a fact
of one unknown, or `x >= 0`); and for two integers of either sign that a product
joins, the products of their bounds. Each is the product of two facts at least
zero. The set is read off the problem, not the search. Values that break the
goal and respect every product are a counterexample (LUS3001); finding neither
those nor a certificate is LUS3008, which shows the values and the product they
break.

**A counterexample** gives each unknown of the integer sort a natural number and
each of the rational sort a rational, `m/n` in lowest terms; an atom of type
`Integer` is shown as `u - v`.

**In the core** the hole is a `decided` term (section 3), whose hypotheses come
from those of the scope, the equations of the steps and the made ones, in that
order; the `P` of a goal `Not(P)` is read off the goal. Two `decided` terms
with the same goal are the same term: conversion compares only their goals, so
`nth(items, index, _)` written twice is one value.

**Contents.** Before a goal is decided and before a read is checked, the checker
brings every `content_at` and every `length` of a content to a constructor
where it can, each step asking 3.1 its condition:

- `content_at(update(c, i, v), j)` is `v` when `Equal(i, j)` and
  `NaturalLess(j, length(c))` hold, and `content_at(c, j)` when `Not(Equal(i,
  j))` does;
- `content_at(append(l, r), i)` is `content_at(l, i)` when `NaturalLess(i,
  length(l))`, and `content_at(r, truncated_difference(i, length(l)))` when
  `NaturalLessOrEqual(length(l), i)`;
- `content_at([e; n], i)` is `e` when `NaturalLess(i, n)`;
- `content_at(take(n, c), i)` is `content_at(c, i)` when `NaturalLess(i, n)`,
  and `content_at(drop(n, c), i)` is `content_at(c, natural_sum(n, i))`;
- `content_at(contents(items), i)` is `.Initialized(nth(items, i, p))` with the
  decided `p: NaturalLess(i, length(items))`;
- `length` of `update(c, i, v)`, `contents(items)` and `set_nth(items, i, v)` is
  that of `c` or `items`; of `append(l, r)` the sum; of `[e; n]`, `n`; of
  `take(n, c)`, `n` when `NaturalLessOrEqual(n, length(c))` and
  `truncated_difference(length(c), truncated_difference(length(c), n))`
  otherwise; of `drop(n, c)`, `truncated_difference(length(c), n)`; of an erased
  `Array(T, n)`, `n`.

Where neither `Equal(i, j)` nor its negation is decided, the goal is checked
under each and holds when both hold; otherwise the error shows the failing side
(LUS4008), or LUS9002 where the splits spend the work of the definition.
`content_at` and `update` are total: out of range, `.Uninitialized` and no
change. Each step is a lemma of the prelude, `update_writes_its_index`,
`append_keeps_left_contents` and the others, so the trusted base gains
`array_length` alone.

**`Full`.** `Full(content)` of the prelude says that a content is full:

```
public Filled = function (T: Type = _, value: T) -> ghost Type { FilledRep(layout(T), rep(value)) };

public Full = ghost type (T: Type = _, content: Content(T)) {
    public Full(value: T = _, filled: Filled(value)): Self(.Initialized(value)),
};
```

It is a goal form, and a read asks it (section 2.10). It holds where the
closure of 3.2 over the content, after the steps, holds `.Initialized(v)` with
`Filled(v)`, `v` being what the read gives; where the steps split and each side
holds such a value, by the `match` of the split; and at `content_at(cells, i)`
of the cells of an `Array(U, n)` that is `Filled`, with `NaturalLess(i,
length(cells))`, by `content_of_filled_cells_is_full`. A content that is the
`match` of a scrutinee is full under a `match` on it again. Any other content is
not, and the read is LUS4005.

**`Filled`.** `Filled(value)` says that every cell of every array in `value`,
at any depth, is full, so `Full` is deep. It is defined over the layout of `T`
(section 2.10). A hole of it is decided by looking at `T`, then at the value
(LUS4005), and the checker writes the proof with the lemmas of the prelude:

- at a type that holds no array, every value is filled:
  `value_without_array_is_filled(value, .Reflexivity)`. A type holds an array
  when it is an `Array`, has a field in the program that holds one, or is
  `Unaligned` of one; an address and a function type hold none;
- at an `Array(U, n)`, where `Filled` computes to `FilledCells(U, cells)`, the
  list of cells is read as written, each cell
  `.Initialized(x)` with `x` filled at `U`: a list written out, `contents(l)`
  with each value of `l` filled, `append`, `replicate`, `take`, `drop` and
  `update`, by `prepend_keeps_cells_filled`, `contents_of_solid_type_are_filled`,
  `append_keeps_cells_filled`, `replicate_of_filled_is_filled`,
  `take_keeps_cells_filled`, `drop_keeps_cells_filled` and
  `update_with_filled_keeps_cells_filled`; a cell `.Uninitialized` fails;
- `nth(items, i, in_bounds)` is filled when every value of `items` is
  (`element_of_filled_contents_is_filled`);
- a tuple or a `type` whose layout computes is read field by field, and
  `pack(x)` at `Unaligned(U)` at `U`;
- a fact `Filled(v)`, or `function (value: T) -> Filled(value)`, answers for
  what is not written, and a value in hand is filled by `held(value)`, which
  only the checker writes and the kernel takes of a value in hand alone;
- a type whose layout is not known may hold an array, and needs such a fact.

```
public Solid = function (T: Type) -> ghost Type { function (value: ghost T) -> Filled(value) };
```

`Solid(T)` is `Filled` of every value of `T`, decided where `T` holds no array.
Its binder is erased, so it holds at a `linear` type as at a `free` one. A
generic function that reads a `T` whole takes `solid: Solid(T)`.

### 3.2 Decided equality

A hole whose expected type is `Equal(a, b)`, at any type, is decided by
congruence closure over the `Equal` hypotheses of 3.1. A lemma is no
hypothesis: the closure uses what a program calls, and instantiates none.

- Both sides and every hypothesis are first brought to normal form by
  computation, which includes the externals that reduce on literals (section
  2.15) and the steps of the contents of 3.1. The closure itself does not
  compute. Two sides that convert (section 2.3) are proved by `.Reflexivity`.
- `a` and `b` are equal when the hypotheses say so up to symmetry,
  transitivity and congruence. Two `Natural`, `Integer` or `Part` arguments
  are equal where 3.1 decides it.
- Congruence is taken at each argument whose position the type of the result
  does not mention; an argument whose binder is a proposition is skipped, so
  `nth(items, i, p)` and `nth(items, j, q)` are equal where `i` and `j` are.
  Where a later parameter's type mentions a position whose arguments differ,
  the later argument of one call is cast along the equation (section 1.5) and
  compared with the other's. The proof is `congruence` over the tuple of the
  arguments that differ.
- A field `e.f` whose type does not depend on the value is the function that
  takes the field, applied to `e`. A hypothesis `Equal(e, (a, b))` says
  `Equal(e.f, a)` of each such field.
- A goal between `contents(x)` and a list of cells all `.Initialized` is the
  goal between `x` and the list of their values.
- No congruence is taken under a call that is no term (rule 6 of 1.3).
- A call of `bitwise` is not computed; two are equal when their arguments are.

**Constructors.** These hold of every `type`, one with an index too: they are
how `Equal` computes (section 1.5). `Natural` and `Integer` are read by 3.1. A
function call is not injective.

- Constructors are injective, except `.Class` of a quotient (section 1.5):
  `Equal(.C(a), .C(b))`, one side written with the constructor and the other
  written with it or computing to it, says `Equal(a, b)` of each field whose
  type depends on no other field, and again of a field written with a
  constructor.
- Constructors are disjoint: `Equal(.Prepend(head, tail), .Nil)` is a
  **contradiction**, giving `Empty` by the `match` with no branch on it, and it
  decides every goal of 3.1 and 3.2 in scope.
- Both hold of what the closure makes equal, read again until nothing is new;
  each equation taken apart spends the work of the definition (LUS9002 where it
  runs out).
- What the constructors say of a hypothesis is a fact of the scope, held by a
  `decided` term of 3.1 that reads it. A parameter of a goal of function type
  is read as it stands.

**Differences.** The closure reads `Not(Equal(c, d))` at a type 3.1 does not
read. A goal `Not(Equal(a, b))` holds where, with `Equal(a, b)` added, the
closure makes the two sides of such a hypothesis equal. A `Not(Equal(c, d))`
whose sides the closure makes equal is a contradiction for every goal of 3.2;
for a goal of 3.1 the program brings it in, `none: Empty = _;`.

The chain proves the goal at the type it is stated at: an equation between two
erased arrays at `List(Content(T))` (section 2.10) proves nothing at `Array(T,
n)`; `equal_contents_give_equal_arrays` goes from one to the other.

**Cases.** A refutation, a goal `Not(Equal(a, b))` or `Empty`, that waits on a
`match` stuck on a value `s` of a `type` with no index is decided by cases: one
branch per constructor, with `Equal(s, .C(fields))`, in which the goal and the
hypotheses that wait on `s` reduce. The number of splits is a limit of the
compiler. An equality is not split.

A contradiction decides goals only. A branch whose hypotheses contradict still
gives a value of its type: `match h { }`, or `none: Empty = _; match none { }`.

The outcome is a proof or LUS3002, which shows the two normal forms and the
first place where they differ. The proof is a chain of `transitivity`,
`symmetry` and `congruence` that the core checks, its arithmetic leaves the
`decided` terms of 3.1. No rule about `List` is built in but the steps of the
contents: a program brings the instance of a lemma into scope, `grown =
length_of_append_is_sum_of_lengths(held.items, .Prepend(item, .Nil));`.

**The same address.** The search for a token (section 4.6) compares addresses.
Two are **the same** when `Equal(p, q)` is decided here: inside an array,
`at_cell(at, i)` and `at_cell(at, j)` when 3.1 decides `Equal(i, j)`, and so the
`from` of an `at_offset`. Two ranges that start at one place and whose counts
3.1 decides equal are the same, the token cast along the count and its length
proof. An address inside a range of a range is brought into the array by the
three laws of addresses of `memory.lus` (section 2.10).

Two addresses are **apart** when the closure holds `Not(Equal(p, q))`, which the
facts of the tokens give (section 4.6), or when they are inside two fields of
one record before any cell of an array, two cells or two ranges of one array
that 3.1 decides do not overlap, inside two cells of static memory, or one
inside a cell of static memory or the frame and the other inside a constant,
or one inside a local with an address and the other inside a cell of static
memory.

A candidate proved the same answers. Where none is, one not proved apart is
LUS4008, with the counterexample of 3.1: "I do not know that `p` is `q`: `p =
16`, `q = 24`".

### 3.3 No size

**A tag.** A `type` needs a tag when two of its constructors may meet: their
result types, unified as in 2.6 with the parameters and both constructors'
fields as variables, do not rule one of them out. This is decided once, at the
declaration, with the indices compared by conversion (1.5); an equation left
open counts as meeting, and a limit of the compiler there is LUS9002. `Option`
needs one; `Equal`, `Accessible`, `Unit` and `Holds` of `chain.lus` do not. A
type whose indices leave one constructor at each instance is laid out as one
with a tag, less the tag (section 5).

The tag is what rule 2 of 1.3 asks: a `type` that is used once and needs a tag
is in the program, so `Option(Access(at, value))` is `linear`.

**No size.** A type has no size when its layout, read with the classes of the
locals in scope, has no byte (sections 2.10 and 5):

- a type of class `tracked` or `ghost` has none, so a type variable `P: tracked
  Type` or `P: ghost Type` has none, and that sort is how a generic declaration
  states it;
- a declared type of class `free` or `linear` has the size the backend gives
  it; an `Array(T, n)` of a closed `n` has none when `n` is 0 or `T` has none,
  and so `Unaligned(T)`;
- a tuple type has none when no field in the program has one;
- a `type` of class `free` or `linear` has none when no field in the program
  of any constructor has one and it needs no tag, or when every constructor
  but one is never built: `Result((gate: Gate), Exited)`;
- a function type that runs has a size, a code address;
- so has a type whose layout is not known: a type variable of sort `Type`,
  `linear Type` or `free Type`, an array of a length that is no number, a type
  that holds itself in a field in the program, and `Text`.

Class and size are two questions: `Tok = linear type { Tok }` is `linear` and
has no size, and `stored: ghost u64` has none at that binder. A program states
it with `NoSize(T)` of the prelude:

```
public NoSize = function (T: Type) -> ghost Type { size_of(layout(T)) == 0 };
```

A hole of that type is proved by `.Reflexivity` where the size computes to `0`,
or by a fact in scope, `NoSize(T)` or a function that gives one, matched
first-order against the goal; otherwise LUS3003, with the reason. Conversion
knows no class of a local, so `NoSize(P)` of a type variable needs a fact.

### 3.4 Equal types

Where a value of type `A` stands where `B` is expected, and the two are one
type former applied to arguments that differ, the checker proves each pair of
differing arguments equal by 3.1 and 3.2 and inserts the `cast`. It does so
once both types are fully known. At an argument of type `Type` it does so only
where both are again one former that unification takes apart, a `type`,
`Pointer` or `Array`, and then on their arguments. On failure the error is the
type mismatch, followed by the equation not proved.

The place of a call meets its result before its entries are checked, except
where the result names a binder whose entry is a name or a call: then after,
and so `make2(c = a, d = b, w)` where `Span(x, b)` is expected is a `Span(a,
b)`, cast along `a == x`.

The cast goes one argument at a time, left to right: with `A` as `F(a1, ...,
an)` and `B` as `F(b1, ..., bn)`, position `i` has the family `function (x) {
F(b1, ..., x, ..., an) }`, nested formers around it for a pair inside a `Type`
argument. Where the type of a later argument depends on position `i` the
family is no type, and the program writes the `cast` with its `Family`. `F` is
a `type`, a declared former, or a stuck call of a type former; tuple and
function types are compared as they are.

The function of a `congruence` the checker writes, for a move of 4.6, a hole or
a request, names nothing of the scope that a lambda does not capture: the values
it would name are passed in a tuple first, `function (held: H, x: A(held)) {
.. }`, by `congruence_with` of the prelude. A value is a variable with its
fields taken, `vector.items`; the tuple also takes each value whose type names
one it takes. It is erased.

`Pointer`, `Array` and `FixedInteger` are injective: unification takes them
apart as it does a `type`. With `same: count + extra == capacity` in scope, a
`Pointer(Array(T, count + extra))` where a `Pointer(Array(T, capacity))` is
expected is cast. Where conversion already makes the two equal there is no
cast. A `cast` compiles to its argument (section 5).

A token in scope is compared with what a request asks as section 4.6 says.

`Pointer(S)` of a some-type `S` against `Pointer(F(p))` of its full type is no
cast: where an access to the cell or the shell of its cut states
`.Initialized(value)`, and `p` are the parameters `value` packs, the address is
viewed at `F(p)` (section 2.10); otherwise it is the mismatch.

### 3.5 `Valid`

`Valid(T, bytes)` of `bytes.lus` says that `bytes`, a list of `size(T)`
contents of `Byte`, is a value of `T`. `from_bytes` asks it, and an access to
bytes owes it to become an access to a cell of `T` (section 2.10):

```
public Valid = ghost type (T: Type, bytes: List(Content(Byte))) {
    public Valid(
        value: T,
        whole: whole(layout(T)) == .Yes,
        long: length(bytes) == size(T),
        filled: Filled(value),
        bounded: Bounded(value),
        read: Reads(layout(T), rep(value), bytes, 0),
    ),
};
public from_bytes = ghost function (T: Type = _, bytes: List(Content(Byte)) = _, valid: Valid(T, bytes)) -> T {
    valid.value
};
```

- `whole(layout)` is `.Yes` where the bytes of a value give all of it: no field
  erased or tracked, no scalar the address of code, no type of several
  constructors without a tag, no array of a count above zero of cells of no
  size, at any depth, and at the niche shape no field of any record held at
  `ghost` or `tracked`. A type of class `ghost` or `tracked` is not whole.
- `long` is the length (below).
- `filled` is `Filled(value)` (section 3.1): bytes do not tell an empty cell
  from a full one, so the value says it.
- `bounded` is `Bounded(value)`: at each address of the value, at any depth,
  the number is not zero and a cell of the type it points to ends below `2^64`
  (section 2.10).
- `read` says that the bytes at the place of each scalar are its word: an
  integer `number(low_byte(..))` of its pattern, lowest byte first; a `Byte`
  itself, any full byte; an address its eight pieces, in order; at the tag
  shape the number of the constructor, `digits(choice(..), tag)`, in the first
  `tag` bytes and its record at `start`; at the niche shape, for the `j`-th
  constructor other than `held`, `digits(low + j, width)` at `at`, and the
  record of `held` for that one. Every other byte is free and may be
  `.Uninitialized`. Every target puts the lowest byte first.

Two proofs of one list of bytes hold one value (law `from_to_bytes`). A content
`.Initialized(from_bytes(valid))` is full by `valid.filled`.

**The hole.** A hole of type `Valid(T, bytes)` is filled by the checker with a
term the kernel checks (LUS3005 when it fails). It reads the value off the
bytes by the layout of `T`, then proves each field:

- the value: `item` where the bytes are `to_bytes(item)` at its type;
  otherwise each scalar from the bytes at its place, an integer
  `from_numbers(values)`, a `Byte` the byte, an address `address_as(of, T = T)`
  of the address whose eight pieces are there, a type with a tag the
  constructor its tag names. No list of numbers is an address: a number becomes
  one by `with_address` or `from_exposed` only;
- `whole` and `read` by computation, with `numbers_read_as_integer`,
  `numbers_at_read_as_integer` and `pieces_of_retyped_address_are_same`;
- `long` by 3.1, `filled` as a hole of `Filled`, `bounded` below.

A tag is read from closed numbers, except a tag byte `bytes.number(n = t)` with
`t` a `u8` of the scope: the proof is a `match` on `t == i` for each
constructor `i`, and past the last `tag_past` asks 3.1 that the facts keep `t`
below the count of constructors (`tag_after` adds one fact per `.No`). A tag of
several bytes is read so one byte at a time from the lowest, `tag_past_last`
refuting 255: the tag of `#[tagged(u16)] type { A(x: u8), B(y: u8) }` is read
with `top: high == 0` and `below: low < 2` in scope. A niche is read from closed
numbers only. At a function type no bytes are a value; at a type whose layout
is not known only a fact in scope answers.

**The bytes of a value.** `to_bytes` of `bytes.lus`:

```
public to_bytes = function (T: Type = _, item: T) -> List(Content(Byte)) {
    fit(size(T), serialize(layout(T), rep(item), 0))
};
public length_of_bytes_is_size = function (T: Type = _, item: T) -> length(to_bytes(item)) == size(T) { .. };
```

`serialize` places each scalar, tag and record where `Reads` reads them, an
integer as `fixed_integer_bytes(x)` (`low_byte(n)` being the `u8` of
`natural_total_remainder(n, 256)`, law `natural_low_byte`), and
`.Uninitialized` in every free byte and for an empty cell; `fit(count, bytes)`
takes the first `count` bytes and pads with `.Uninitialized`. The checker
unfolds a call of `to_bytes` only where conversion compares it with a term of
another head.

```
public serialized_value_reads_back = function (
    layout: Layout,
    value: Rep(layout),
    laid: laid_apart(layout, value) == .Yes,
) -> Reads(layout, value, fit(size_of(layout), serialize(layout, value, 0)), 0) { .. };
public external layout_apart: function (T: Type = _, value: T, whole: whole(layout(T)) == .Yes)
    -> laid_apart(layout(T), rep(value)) == .Yes;
public to_bytes_reads_back = function (T: Type = _, item: T, whole: whole(layout(T)) == .Yes)
    -> Reads(layout(T), rep(item), to_bytes(item), 0) { .. };
```

`laid_apart` says that the parts of a layout lie apart; `layout_apart`, the
one law of the reading, says it of every whole type. So at the type of `item`
the checker proves `read` by `to_bytes_reads_back` and `long` by
`length_of_bytes_is_size`, and a value in hand gives `Filled` and `Bounded`.

At another type, `to_bytes(value)` is read byte by byte by the layout of the
type of `value`: an address field gives its eight pieces, padding
`.Uninitialized`, an erased or tracked field nothing, a written tuple or
constructor its fields, and a value of a type with a tag only where it computes
to a constructor. A byte no rule reads fails the hole, and the error names it.

**The bytes of an array** are read cell by cell as the list is written,
`.Initialized(x)` giving the bytes of `x` and `.Uninitialized` `size(U)` empty
bytes. Of a cell that is not written, and of every cell from the first part of
the list that is not written on, nothing is known: so `to_bytes(cells)` with
`cells: ghost Array(u8, 4)` is no `u32`. A value in hand holds no empty cell,
so at its own type its bytes are a value.

**The bound of an address.** `Bounded` asks the bound of a `Pointer` of each
address the value holds, at every `Pointer` of the type, under `Unaligned`, in
a constructor a tag names and in the record `held`:

- an address in hand (section 2.10), a variable held in the program or a field
  of one, has it: `held_bounded` gives `Bounded` of a value in hand;
- `address_as(of, T = T)` has it where `of: Pointer(U)` has and `size(T)` is at
  most `size(U)` (`retyped_smaller_address_keeps_bound`); at a larger `T`,
  `address(of) + size(T) < power_of_two(64)` is a goal of 3.1
  (`retyped_address_is_bounded`), which `placed` of an access in scope can
  give;
- an address not in hand has both bounds as goals of 3.1, `0 <
  natural(address(of))` and the one above.

Otherwise the hole fails (LUS3005), naming the address and its type. Every
`Pointer` made from bytes goes through `Valid`, by `from_bytes` or `as_value`.
The pieces of an erased address such as `at_cell(at, i)` are in no hand, and owe
the bound.

**`Kept`.** `Kept(T, bytes, part)` is what `as_value` owes beside `Valid`
(section 4.6). The move writes no byte, so the bytes are to be those of the
value the cell then holds. At part 1 they may hold more, a full byte where the
value has none being forgotten; below part 1 another holder may keep them, and
they are the bytes of the value exactly:

```
public Kept = ghost type (T: Type, bytes: List(Content(Byte)), part: Part) {
    public Alone(whole: whole(layout(T)) == .Yes, alone: part == 1),
    public Exact(value: T, whole: whole(layout(T)) == .Yes, filled: Filled(value), same: to_bytes(value) == bytes),
};
```

A hole of it is filled as one of `Valid` (LUS3005): `.Alone` where the part
is `1` by conversion (a variable part is below 1), `.Exact` otherwise, `same`
by computation where the bytes are `to_bytes(value)` and by a lemma otherwise:

```
public Pads = function (layout: Layout, value: Rep(layout), bytes: List(Content(Byte)), at: Natural) -> ghost Type { .. };
public read_and_padded_bytes_are_to_bytes = function (
    T: Type = _,
    item: T,
    bytes: List(Content(Byte)),
    whole: whole(layout(T)) == .Yes,
    long: length(bytes) == size(T),
    read: Reads(layout(T), rep(item), bytes, 0),
    pads: Pads(layout(T), rep(item), bytes, 0),
) -> to_bytes(item) == bytes { .. };
```

`Pads` says that every free byte is `.Uninitialized`, so below part 1 a full
byte in padding is refused. Past a stretch whose count is no number, `same`
holds only where the type leaves no byte free.

**An empty cell over bytes.** `as_uninitialized` owes `Equal(whole(layout(T)),
.Yes)` and no `Valid`: bytes keep no erased field. At `(a: Atom, y: u8)` with
`Atom` of class `ghost` the layout is not whole, and the one byte stays an
empty `u8` (LUS3002).

**The number of a piece.** For `k` below 8, `natural(bytes.value(bytes.piece(of,
k)))` is `natural_total_remainder(natural_total_quotient(natural(address(of)),
power_of_two(natural_product(8, k))), 256)`, by the law `value_piece`.
`freeze_bytes` leaves that number where it was given a piece (its result
`pieces`). The equation exposes nothing.

**`Plain`.** `Plain(T)` says that every list of `size(T)` numbers is a value of
`T`:

```
public Plain = function (T: Type) -> ghost Type {
    function (values: List(u8), long: length(numbers(values)) == size(T))
        -> Valid(T, contents(numbers(values)))
};
```

A hole of it is the hole of `Valid` under the two binders. It is decided where
`T` asks no more of each byte than to be a number or free: integer types,
`Byte`, `Unaligned` of one, and arrays, tuples and records of those. It fails
(LUS3005) at a `Pointer`, a type with a tag, a function type, an erased or
tracked field, and a type whose layout is not known; a type variable takes it
as a premise. `device.read` asks it (section 4.2). At an array the proof is
`array_of_plain_is_plain(E, n, sized, each)(values, long)`, `sized` being
`NaturalLess(0, size(E))`, so no cell is written out.

**The length.** The hole owes `Equal(length(bytes), size(T))` first, a goal of
3.1, the length read off the form of the list by the table of 2.10 with
`length_of_append_is_sum_of_lengths`, `length_of_replicate_is_count` and
`contents_keep_length` as hypotheses (LUS3005, with what LUS3001 shows). A type
no bytes are a value of, or whose layout is not known, fails before.

The bytes are then read as a written list. Bytes before the first stretch whose
count is no number are read at their place; past it, nothing is, except where
the stretch is `contents(numbers(values))` and ends the list: its numbers are
read in order, an integer by `numbers_at_read_as_integer`, a `Byte` by
`number_at_reads_as_byte`, with indices below the length by 3.1.

### 3.6 Depth

```
public external depth: function (P: Type) -> Natural;
```

`depth(P)` of the prelude is the largest bound of a `Mask` the type `P` reaches
(section 4.8), `0` where it reaches none. The checker computes it from `P`:

- `Mask(thread, .At(b))` reaches `b`. A `Mask` at `.Top` is above every level,
  and one whose bound does not reduce to `.At(b)` reaches `depth` of itself, an
  atom;
- a `type` and a tuple type reach what the types of their fields reach. A
  declared former reaches what its type parameters reach, a family what it
  reaches under its binders;
- a `type` met again at all the same parameters, as `Self` or anywhere after
  it was read to its end, reaches nothing more, and so where its parameters
  differ only in which binders inside the type they name. At other parameters
  it is read again where it stands: with `Step(back: Trade(P, Q, bound = n),
  other: Self(9))`, `Far(3)` reaches 3 and then 9. A reach that does not end
  stops at a limit of the compiler, 256 formers nested and 10,000 in all, a
  `type` read again at the same parameters not counted (LUS9002). A bound that
  names a binder inside the type is never below a level;
- a `match` that does not reduce reaches what its branches reach. Met again on
  the same terms, or on pieces its branches bound (a variable a branch bound in
  the place of a term that reduces no further, the other terms the same or
  reducing on neither side), it adds nothing, by induction; on other terms it is
  read again. A call of a definition that does not reduce is an atom;
- an erased or tracked function type reaches what its binders and result
  reach;
- `Trade(Give, Get, bound)` reaches what `Give` and `Get` reach, and `bound`;
  `trade.make` owes that the kept part reaches no more (section 4.9);
- an `Invariant` and a `proposition` reach nothing (rule 4 of 1.3), nor does
  any other type.

`NaturalLess(depth(P), level)`, what the level of an invariant owes, is a goal
form: one `NaturalLess(bound, level)` per bound `P` reaches, in the order of
the type, each by 3.1, or `NaturalLess(0, level)` where there is none.
Elsewhere in a goal of 3.1, `depth(P)` is one unknown, the largest of its
bounds, read as nested `natural_maximum`; whoever checks the certificate
computes the bounds again. A bound that is a binder inside `P` leaves
`depth(P)` an atom.

A part of `P` that nothing computes, a type variable, an application of a
variable, a call that does not reduce, is one more bound, `depth` of that part,
unless a fact in scope bounds it: `NaturalLessOrEqual(depth(P), depth(Q))`,
`NaturalLess(depth(P), .Successor(depth(Q)))`, or a function type that ends in
one, matched as a fact of 3.7; the part then reaches what `Q` reaches. The
decided term holds each such fact. So the law `shallow` of an allocator bounds
`A.Owned(…)` by its type (section 4.7), and a generic declaration takes `deep:
NaturalLess(depth(P), level)`. When it fails the error is LUS3006, with the
`Mask` reached and where.

### 3.7 `Splits`

```
public external Splits: function (T: Type) -> ghost Type;
```

`Splits(T)` of the prelude says that every token a content of `T` holds, at any
depth, has a part, so an access to a cell of `T` may be split by part (section
4.6). A hole of it is decided by looking at `T`:

- an `Allocation`, a `Stake`, a `Seen`, a `Shell` and `A.Owned(instance, at,
  part)` of an `Allocator` (section 4.7) split; an `Access` to a cell of `U`
  splits when `U` does;
- any other declared type of class `tracked` does not: a `Host`, a `Prophecy`,
  an `Own`, a `Trade`, a `Cell`, a `SequentialCell`, a `Turn`;
- a declared type of class `free`, `linear` or `ghost` splits, an `Array(T, n)`
  when `T` does;
- a `type` and a tuple type split when every field of every constructor does,
  `Self` at all the same parameters counting as one that does; a `Device`
  splits;
- a function type splits;
- a `match` that does not reduce splits when each branch does (3.6);
- a type variable of sort `free Type` or `ghost Type`, or an application of a
  variable whose type ends in one, splits; on any other, a fact in scope
  answers, `splits: Splits(T)`.

When it fails the error is LUS4019: "the content holds a `Prophecy`".

### 3.8 `Objective`

```
public external Objective: function (P: Type) -> ghost Type;
```

`Objective(P)` of the prelude says that a `P` does not depend on what a thread
has seen (section 4.10), so any thread holds it as it is. `create` and `close`
owe it of the content of an invariant any thread opens (section 4.8), and a
move between threads with no memory order asks it (section 4.10). A hole of it
is decided by looking at `P`:

- a type of sort `proposition` is objective, with no look inside (rule 4 of
  1.3);
- `At(Q, v)`, `Invariant`, `Permanent`, `Stake`, `Own`, `Allocation`, `Cell`,
  `SequentialCell`, `Wrote` and `Prophecy` are;
- `Access`, `Frozen`, `In`, `Seen`, `Turn`, `Mask`, `Acquires` and `Releases`
  are not, nor any other declared type of class `tracked`;
- any other declared type of class `ghost` or `free` is; one of class `linear`
  is where this list says so, as `Thread(R)`, and `Array(T, n)` when `T` is;
- a `type` and a tuple type are objective when every field of every
  constructor is, erased ones included, `Self` as in 3.7: `ArrayList` is not;
- a sort is, and a function type is (section 2.5). What an index of a type
  names does not count;
- a `match` that does not reduce is when each branch is (3.6);
- on a type variable of any sort, an application of a variable or a
  projection, and a call that does not reduce, a fact `Objective` in scope
  answers, asked at every part of `P` before looking at it (section 3).

A type that is not objective is made so under a stamp, `At(Q, v)` (section
4.10). A hole that fails is LUS3007, which names the token and where it
stands: "the content holds an `Access`: put it under `At`".

**`Capturable`.** `Capturable(P)` of the prelude says that `P` is objective held
at `ghost`, as what a lambda captures is (section 2.5). It is decided as
`Objective` is, except that a declared type of class `tracked` counts as
objective, a token held at `ghost` being no resource; a fact of one thread,
`In`, still does not. A fact `Capturable` or `Objective` in scope answers for a
part not decided.

```
public external Capturable: function (P: Type) -> ghost Type;
```

### 3.9 The classical module

`classical.lus` of the library adds choice, and excluded middle proved from
it. No other file of the library imports it, so a proof that does not import
it rests on no classical assumption.

```
public Nonempty = proposition type (T: Type, objective: Objective(T) = _) {
    public Nonempty(value: T),
};

public external choice: ghost function (T: Type = _, objective: Objective(T) = _, nonempty: Nonempty(T)) -> T;

public excluded_middle = function (P: proposition Type) -> Or(P, Not(P)) { ... };
```

- `Nonempty(T)` holds a value of `T`, so `T` is objective (rule 4 of 1.3), and
  `choice` never gives a thread a fact it has not seen.
- `choice` is the one `external` of the module. Its `nonempty` is a proof, so
  two calls at one `T` are one value (section 1.5).
- `choice` is erased: what it gives stands in erased positions only, a `match`
  on it in code that runs is LUS4003, and having no equation it is stuck under
  `constant` (LUS2029).
- `excluded_middle` is proved from `choice` alone, by Diaconescu's argument. It
  gives a proof and decides no data.
## 4. Resources

### 4.1 Private constructors

A resource (`ArrayList`, `Stack`, `Thread(R)`) or a token (`Host`, `Access`,
`Allocation`) is a type that is used once, of class `linear` or `tracked`
(section 1.1), by declaration or by a field, and whose constructor is not
reachable: it is `external`, or its constructor is not exported. So every
value of it comes out of a function of its module, and lands in a binder
that the function's type controls. A module declares such a type `linear
type` or `tracked type` with a private constructor (section 2.4), and writes
the constructor where it makes a value; the search never builds one (section
4.6).

### 4.2 The tokens of the library

A token is a value of class `tracked` (section 1.1). A call does not write
it: the checker finds it (section 4.6). `Access` is in section 2.10, and the
tokens of invariants, ghost state and atomics are in sections 4.8 to 4.10.

**`Host`.** `Host` of `effects.lus` is the right to do anything observable.
Its index is the **trace**: the events done so far, newest first. An
**effect** is a function that takes the `Host` at a trace and gives it back
with what it did in front, so the order of two effects is in their types.

```
public Event = ghost type {
    public Read(descriptor: i32, bytes: List(u8)),
    public Wrote(descriptor: i32, bytes: List(u8)),
    public Put(text: Text),
    public Spawned,
    public Joined(did: List(Self)),
};

public external Host: function (done: List(Event)) -> tracked Type;

public external puts: function (
    done: List(Event) = _,
    host: Host(done) = _,
    text: Pointer(Text),
    bytes: ghost Text = _,
    part: Part = _,
    read: Access(text, bytes, part = part) = _,
) -> (host: Host(.Prepend(.Put(bytes), done)), read);

public external fork_host: tracked function (done: List(Event) = _, host: Host(done) = _)
    -> (host: Host(.Prepend(.Spawned, done)), child: Host(.Nil));
public external join_host: tracked function (done: List(Event) = _, did: List(Event) = _, host: Host(done) = _, child: Host(did))
    -> (host: Host(.Prepend(.Joined(did), done)));

public Exited = tracked type { };
public external exit: function (done: List(Event) = _, host: Host(done) = _, status: u64) -> Exited;

public open_heap = tracked function (done: List(Event) = _, host: Host(done) = _) -> (host = _, heap: Heap) {
    (heap = .Heap)
};
public close_heap = tracked function (done: List(Event) = _, host: Host(done) = _, heap: Heap = _) -> (host = _) {
    .Heap = heap;
};
```

`Put` is a line that `puts` wrote, `Read` and `Wrote` the bytes a call moved
through a descriptor, `Spawned` the start of a thread and `Joined` its end,
with what it did. `puts(text = "hello");` finds the `Host`, and `done` from
it; the access to a string literal is its `Frozen` (section 4.6).

`fork_host` gives a thread that starts a `Host` at `.Nil`, and `join_host`
takes it back at what the thread did. Every event of `did` happened between
the `.Spawned` and the `.Joined(did)` around it, and two `Host`s between
those points are not ordered. A child `Host` is a token, so the trace of a
child is never lost. `threads.spawn` and `threads.join` write the same two
events (below).

A body that holds two `Host`s sets one aside: `set_aside(host)` gives an
`Aside(done)`, `take_back` gives the `Host` back with what was done on it in
front, and `put_back` sets it aside again. `Aside`'s constructor is private
to `effects.lus`, so the search for a `Host` does not see the one inside
(LUS4020). The three are tracked functions.

**`main`.** `main` is that of the root module, the file named on the
command line (section 5). It has one of three types (LUS6005):

```
main = function (host: Host(.Nil)) -> (host: Host(_)) { ... };
main = function (host: Host(.Nil)) -> Exited { ... };
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { ... };
```

A root module built with no `main` is LUS6005 too, at the start of the file.
A call of `main`, a `self` inside it, and its name as a value in code that
runs are LUS2041: a second run would get a second `Mask` of the first thread
and a second access to each cell of static memory.

Beside its `Host`, four kinds of token are in scope in `main` from its first
statement, with no name: the access to each cell of static memory, the
`Device` of each declared value, `Mask(invariant.first, .Top)` (section
4.8), and the `Blocking` of the first thread. At its `}` these may be left:
any token at an address inside a cell of static memory, the `Device`s, the
`Mask` at `.Top` and the `Blocking`. A cell of static memory holds there
`.Uninitialized` or a content of class `free` (LUS4006); a content not known
to be `.Uninitialized` counts as full. Any other token left there is
LUS4001.

**The trace of a function.** A function with effects takes `done:
List(Event) = _, host: Host(done) = _` and gives `host: Host(append(_, done))
= _`. The `_` is a field of the result with no name (section 2.3), what the
body did, which the checker finds at each exit; a caller learns only that
its trace came back with something in front. A function whose caller needs
its events writes them, `-> (host: Host(.Prepend(.Put("b"), .Prepend(.Put("a"),
done))))`, and conversion checks them.

Where a result or a state of a loop asks `Host(append(did, done))` with
`did` not written, and the `Host` in scope is `Host(held)`, `did` is what
`held` has in front of `done`: each `.Prepend` is taken off in turn; an
`append` whose front is stuck, what a callee did, is one layer; a `match`
stuck on its scrutinee is a `match` in `did`; and on a path that gives an
`Exited`, `did` is the `match` with no branch on the `Exited` (section 2.6).
The checker proves `Equal(held, append(did, done))` with the lemmas
`append_with_empty_left_is_itself`, `prepend_same`, `append_prepend_front`,
`equal_tails_give_equal_appends`, `append_is_associative`, `symmetry` and
`transitivity` of the prelude, and casts the `Host` along it (section 3.4).
It never reduces `append` over a trace the program holds (rule 6 of 1.3).
Nothing is inferred across functions.

Where a statement ends, each index of a token it made that is built over the
index before, `.Prepend(e, done)` of a trace or `with_last(items, item)` of
an `ArrayList`, is bound to an erased local with no name, which every later
term writes in its place. Every reader reads the local as the index it
stands for.

**`Exited`.** `exit` ends the process and never returns. It takes the `Host`
at any trace and gives an `Exited`, which nothing else gives. A `match` on an
`Exited` is LUS2042. A function that may stop the program says so in its
result, `Result(T, Exited)`, or `Exited` when it never comes back, and its
caller passes the `.Error` up with a binding with exits (section 2.7). A path
that gives an `Exited` owes nothing more (section 2.6): a thread's `run`
gives back neither its `Host`, its `Mask` nor its `Blocking` there.
`Result(T, Exited)` has the layout of `T` (section 5).

**`Heap`.** `Heap` of `memory.lus` is the state of `malloc` (section 4.7):

```
public external heap_instance: Name;
public Heap = tracked type (instance: Name = heap_instance) { public Heap };
```

`malloc` has one instance, `heap_instance`, the default of the index, so a
program writes no name. A `Heap` says nothing of memory, so its constructor
is exported. `open_heap` gives one for the `Host`, and `close_heap` takes it
back.

The `Heap` of the checker's memory (section 2.15) comes from two functions
that the checker runs, and never reaches code that runs:

```
public checker_heap = function () -> constant Heap { .Heap };
public close_checker_heap = function (heap: Heap = _) -> constant Unit {
    .Heap = heap;
    .Unit
};
```

**`Allocation`.** The right to free is a token apart from the access:

```
public Region = ghost type { Malloc, Libc };
public heap: Region = .Malloc;
public libc: Region = .Libc;
public external Allocation: function (T: Type = _, at: Pointer(T), by: Region = heap, part: Part = 1) -> tracked Type;
```

`Allocation(at, by = by, part = part)` is the right to free the allocation
at `at`. `heap` is memory that `malloc` gave, which a `Heap` counts; `libc`
is memory that another function of C gave, which C's `free` takes back. An
`Allocation` has a part, as an access has, and only the whole one frees.

The five operations of `malloc`, the fields of `Allocator` (section 4.7),
are externals of `memory.lus` over the `Heap`, with `move_array`:

```
public external allocate: function (T: linear Type, instance: Name = _, state: Heap(instance = instance) = _, fits: Unit = _)
    -> (state, made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Allocation(at))));

public external allocate_array: function (T: linear Type, instance: Name = _, state: Heap(instance = instance) = _, count: u64, fits: Unit = _)
    -> (
        state,
        made: Option((
            at: Pointer(Array(T, count)),
            access: Access(at, [.Uninitialized; count]),
            allocation: Allocation(at),
        )),
    );

public external resize_array: function (
    T: linear Type = _,
    n: Natural = _,
    instance: Name = _,
    state: Heap(instance = instance) = _,
    at: Pointer(Array(T, n)),
    cells: ghost Array(T, n),
    count: u64,
    spare: drop(count, cells) == [.Uninitialized; truncated_difference(n, count)],
    access: Access(at, cells) = _,
    allocation: Allocation(at) = _,
    fits: Unit = _,
) -> (
    state,
    made: Result(
        (
            to: Pointer(Array(T, count)),
            access: Access(
                to,
                append(take(count, cells), [.Uninitialized; truncated_difference(count, n)]),
            ),
            allocation: Allocation(to),
        ),
        (access: Access(at, cells), allocation: Allocation(at)),
    ),
);

public external deallocate: function (
    T: linear Type = _,
    instance: Name = _,
    state: Heap(instance = instance) = _,
    at: Pointer(T),
    access: Access(at, .Uninitialized) = _,
    allocation: Allocation(at) = _,
) -> (state);

public external deallocate_array: function (
    T: linear Type = _,
    n: Natural = _,
    instance: Name = _,
    state: Heap(instance = instance) = _,
    at: Pointer(Array(T, n)),
    access: Access(at, [.Uninitialized; n]) = _,
    allocation: Allocation(at) = _,
) -> (state);

public external move_array: function (
    T: linear Type = _,
    n: Natural = _,
    count: u64,
    same: count == n = _,
    cells: ghost Array(T, n) = _,
    source: Pointer(Array(T, n)),
    target: Pointer(Array(T, n)),
    from: Access(source, cells) = _,
    to: Access(target, [.Uninitialized; n]) = _,
) -> (from: Access(source, [.Uninitialized; n]), to: Access(target, cells));
```

`allocate` is `malloc(size(T))` and `allocate_array` `malloc` of `count`
times `size(T)`, the product checked; `made` is `.None` for a null and for a
size that does not fit. `resize_array` is `realloc`, and gives the access and
the `Allocation` back as they were where it cannot. `move_array` is
`memmove`. `deallocate` asks the content `.Uninitialized`, and a content of
class `free` is forgotten where that is asked (section 2.10), so a cell that
holds a value used once is not freed (LUS4006). After it, a read through the
address and a second `deallocate` are LUS4018.

```
public external size_word: function (T: Type) -> (n: u64, same: n == size(T));
public external align_word: function (T: Type) -> (n: u64, same: n == align(T));
public external leak: tracked function (T: Type = _, at: Pointer(T), by: Region = _, part: Part = _, allocation: Allocation(at, by = by, part = part) = _);
public external deallocate_libc: function (
    T: linear Type = _,
    at: Pointer(T),
    access: Access(at, .Uninitialized) = _,
    allocation: Allocation(at, by = libc) = _,
);
```

`size_word` and `align_word` give `size(T)` and `align(T)` as words, a
constant of each instance (section 5); for `Array(T, natural(count))` the
size is the count times `size_word(T)`, checked. `memory.leak` gives up an
`Allocation` of any region and part, so the allocation is never freed: an
`Allocation` is otherwise dropped only by an error (LUS4001). Memory of
`libc` is freed by `deallocate_libc`; its `Allocation(at, by = libc)` does
not answer a request for `Allocation(at)`. An `external` that may give a
null address declares `Option(Pointer(T))` (section 5).

**The stack.** `alloca` is C99's variable-length array:

```
public external alloca: function (T: linear Type, count: u64)
    -> (at: Pointer(Array(T, count)), access: Access(at, .Uninitialized));
```

A call of it in code that runs is the cell of a local with an address
(section 2.10) of type `Array(T, natural(count))`, bound in front of its
statement (section 2.7), whose scope is the rest of the block. It has no
`Allocation`, and ends at the `}` of the block, or at the end of each turn in
a loop body, as the cell of a local does (LUS4019, LUS4006). The block
restores the stack pointer at its `}`, so the frame does not grow from turn
to turn (section 5).

**Static memory.** The access to a cell of static memory (section 2.2)
starts in `main`, whole, with the content the cell starts with:
`memory.static(T = u64, value = 0)` gives `Access(counter, 0)`. A function
that uses the cell takes the access as any other. A read or a write with no
access to the cell in scope is LUS4018; two cells of static memory are
apart, and apart from the cell of a local (section 3.2). A constant has no
access but its `Frozen` (section 2.15).

**Devices.** The right to use a register of the hardware is a `Device` of
`device.lus`, whose constructor is not exported:

```
public Device = tracked type (T: Type = _, at: Pointer(T), part: Part = 1) { Device };

public external read: function (T: free Type = _, at: Pointer(T), part: Part = _, device: Device(at, part = part) = _,
                           plain: Plain(T) = _)
    -> (got: T, device);

public external write: function (T: free Type = _, at: Pointer(T), part: Part = _, device: Device(at, part = part) = _, value: T)
    -> (device);
```

A `Device` has a part and no content: it says nothing of what the register
holds. It is objective (section 3.8) and splits (section 3.7). The checker
moves it by six definitions of `device.lus`, `split_device`, `join_device`,
`cut_device`, `mend_device`, `as_cell_device` and `as_array_device`, which
are the moves of an access with no content (section 4.6).

A declared value of type `Pointer(T)`, `external UART0: Pointer(u64);`, is a
symbol (section 2.2), and its whole `Device` is in scope in `main`. No
`Access` is at a declared value: `UART0.dereference` is LUS4018. `read` and
`write` are volatile (section 5), and a value read has no fact. `read` asks
`Plain(T)` (section 3.5), since the hardware gives any bits: at another type
it is LUS3005.

**`Blocking`.** `Blocking` of `effects.lus` is the right to wait on another
agent that may never act. A wait that the clock or the hardware ends does
not ask it.

```
public external Blocking: tracked Type;
```

There is one for each thread, and a function that takes none waits on
nobody. `join` and `finish` of `threads.lus`, `lock` of `mutex.lus`, and
each call of `system.lus` that may wait on a peer ask it and give it back.

**Threads.** `threads.lus` makes a thread with `spawn` and ends it with
`join`:

```
public external Thread: function (R: Type) -> linear Type;

public external spawn: function (
    S: Type = _,
    R: function (state: S) -> Type = _,
    state: S,
    plain: NoMask(S) = _,
    done: List(Event) = _,
    host: Host(done) = _,
    run: function (state: S, thread: ThreadId, done: List(Event), host: Host(done), root: Mask(thread, .Top), may: Blocking)
        -> (host: Host(append(_, done)), root, may, result: R(state)),
) -> (host: Host(.Prepend(.Spawned, done)), made: Result(Thread(R(state)), (back: S, same: back == state)));

public external join: function (R: Type = _, thread: Thread(R), done: List(Event) = _, host: Host(done) = _, may: Blocking = _)
    -> (may, did: List(Event), host: Host(.Prepend(.Joined(did), done)), result: R);
```

- `spawn` takes the state by move, tokens included: what a thread owns is in
  its state, and a token that is not objective (section 3.8) goes to
  another thread only this way. `plain` says that the state mentions no
  `Mask`, `Opened` or `Blocking` (section 4.8).
- `run` gets a `Host` at a trace it does not know, a `Mask` at `.Top` and a
  `Blocking` of its own, and gives them back. The result is `R(state)`, so a
  token in it speaks of the addresses that went in.
- Where no thread could be made, `made` gives the state back with
  `Equal(back, state)`. `start` of `threads.lus` then runs `run` on the
  calling thread, and `finish` joins or gives the result.
- `join` gives the result to the joining thread, which then holds its
  tokens. A `Thread(R)` is of class `linear`: it is joined once, and there is
  no detached thread.
- A thread opens its own `Heap` from its `Host`; one `malloc` is behind every
  `Heap`.
- Two `Host`s are not ordered until a `join` or an atomic cell (section
  4.10) orders them.

`spawn` and `join` are instructions over `pthread_create` and
`pthread_join`; the block of the state and the result is allocated by
`spawn` and freed by `join` (section 5).

### 4.3 Copyable data

Every type of class `free` is copied: an integer type, a function type that
runs, a `Pointer(T)`, and a `type` whose fields in the program are all
`free` and that holds no token. Specification data, `Natural` and `List`,
is of class `ghost`. A generic body copies a `T` only at `T: free Type`, and
the class of an applied type is computed after substitution (rule 2 of
1.3).

### 4.4 Returning a token with a result

A function that gives back more than one thing returns a tuple (section
2.13), and a token it gives back is a field of it: a bare parameter name
gives it back as it was taken, and a field with a type gives it changed.
Nothing else gives a token back: one that a function takes and does not name
in its result does not come back, as `deallocate` keeps the access and the
`Allocation`.

### 4.5 Lambdas

A lambda that runs captures erased variables only, and no lambda captures a
fact that is not objective (section 2.5). So a function value is a code
address and holds nothing. What it needs goes in as an argument that it
takes and gives back, and a token it needs is a binder of its type, as `run`
of `spawn` takes its `Host`.

A function whose type has a binder or a result of a type known to be used
once is an action, and a call through a function value of such a type is no
term. A call through any other function value that is not known is no term
either, unless the value is held at `ghost` (rule 6 of 1.3). Such a call is
bound in front of its statement (section 2.7). A function that makes one
still reduces in a type when it is given a known function that is no action.

### 4.6 Tokens

This section says how the checker finds a token and what it does to the
tokens in scope to answer. What an `Access` is, and what a read and a write
ask of it, is section 2.10.

**A request.** A binder declared `tracked` that a call, a constructor, a
tuple value or a `self` leaves out is found (section 2.3). Its type, with
the arguments the call fixes and the others unknown, is a **request**. The
result of a function, a state of a loop with no start value and the end of a
branch ask the same way (sections 2.5, 2.14 and 2.6). A found binder written
by name, `access = mine`, is answered by that token alone; one written as a
constructor, `nodes = .Prepend`, by the value it builds, whose `tracked`
fields are requests.

**Candidates.** The candidates of a request are the `tracked` values in
scope, named or not, and the `tracked` fields that opening lets out (below):
those of a local that holds a record, at any depth, where the constructor of
the record is visible (section 2.9) or it is a tuple; those of a `tracked`
value whose type leaves one constructor; and those of the contents of the
accesses in scope. A token in the value of a loop, `done = loop (...) { ...
};`, is a field of `done`.

**Facts that the search reads.** An implicit binder whose type is a
`Frozen`, an `Invariant`, a `Permanent` or an `Exposed` is found among the
erased variables and fields of that type in scope and the facts a statement
left with no name: a `Frozen` and an `Exposed` by their address, an
`Invariant` and a `Permanent` by their name. Finding a fact uses nothing, and
where several answer the search takes the first. A proposition of a call is
answered by a hypothesis in scope (section 2.3): with the tokens of its call
where its type holds no unknown, and otherwise where its statement ends,
after every token.

**The search.** A candidate **answers** a request when it has its type
former and each argument the request fixes is proved the same as its own:
by conversion, and for an address, a `Natural`, an `Integer` or a `Part` by
3.2 and 3.1. The arguments the request leaves **open**, a binder the same
call leaves out or a `_` of the signature, are then found by unification.
Then:

- exactly one candidate answers, or pieces that together cover what is
  asked, which the checker mends (below);
- none answers: the request is built where its type allows (below), and is
  otherwise LUS4018, which says where the token went: "there is no access to
  `b` here: `read_b` went to `spawn` at line 12";
- several answer: LUS4020, which lists them, and the call names the one it
  means.

The search never guesses and never goes back, and the order of the tokens in
scope does not matter. A token found is used, counted once (section 1.1),
and what the callee gives back comes into scope with no name (section 2.7).

For an `Access`, an `Allocation`, a `Frozen`, a `Device`, and the `Cell`,
`Seen` and `Turn` of an atomic cell (section 4.10), the address chooses the
candidate, and the rest is found from it. For each candidate the checker
asks whether its address is the same as the one asked or apart from it
(section 3.2):

- one proved the same answers, whatever is known of the others;
- one proved apart does not;
- where none is proved the same, one neither proved the same nor apart is
  LUS4008, with the counterexample of 3.1. A question that a limit of 3.1 or
  3.2 keeps from being decided leaves its candidate undecided, and is the
  error (LUS9002) only where no other candidate is proved the same;
- where all are proved apart, there is no access (LUS4018).

A request that fixes the content, as `deallocate` asks `.Uninitialized`,
compares it with the content of that candidate by conversion, then by 3.2;
where `.Uninitialized` is asked, forgetting comes first (section 2.10). A
failure is LUS3002. Any other token is found by the arguments its request
fixes: a `Stake` by its name, a `Heap` by its type. Two tokens whose types
are definitions over one former, as `Count` and `Handle` of `arc.lus` over
`Own`, are told apart by the arguments that differ; a request that leaves
those open is answered by both (LUS4020).

**Where the search runs.** A request is answered where its statement stands,
with the hypotheses in scope there, so its goals of 3.1 and 3.2 are decided
there. A request that mentions an unknown that is no open argument of its
call waits for the end of its statement; one that still does there is
LUS2002. A call bound in front of its statement is a statement of its own
(section 2.7). In one call the requests that exactly one candidate answers
are taken first; among them, a request of a fixed part takes its part before
a request of the call at a field or a cell of the same token cuts it.

**What a request takes.** A token whose type has a part is taken by part; one
with no part is taken whole.

- A request whose part is fixed, by a literal or by a binder the call writes
  or another argument fixes, takes that part and leaves the rest: the
  difference of two literals, the other part where what is held is a
  `part_sum` with the part asked, and `part_half(p)` where `part_half(p)` is
  asked of `p`. A write asks 1.
- A request whose part is open, `part = _` or a binder only the token fixes,
  takes all that is held. Several open requests that one access answers in
  one call take a half of what is left each, in order, and the last takes
  the rest.
- One access answers requests at its address and at steps below it. An open
  request at a field and one at the whole record take a half each: the
  record takes one half whole, and the field is cut from the other. A request
  at a step below waits for the one above it, and a piece in scope at or
  below its address answers it first.
- Parts of one address are joined when more is asked than one has; pieces
  cut from a part are mended into it first.
- An access splits by part only under `Splits(T)` (section 3.7): every token
  its content holds, at any depth, has a part. Otherwise a split is LUS4019.

```
count_zero = function (n: Natural = _, values: Pointer(Array(u64, n)), cells: ghost Array(u64, n) = _,
                       read: Access(values, cells, part = _) = _)
    -> (count: u64, at_most: count <= n, read) { ... };

same_cells = function (n: Natural = _, a: Pointer(Array(u64, n)), b: Pointer(Array(u64, n)),
                       x: ghost Array(u64, n) = _, y: ghost Array(u64, n) = _,
                       left: Access(a, x, part = _) = _, right: Access(b, y, part = _) = _)
    -> (equal: Decision(Equal(x, y)), left, right) { ... };

keep_half = function (n: Natural = _, values: Pointer(Array(u64, n)), cells: ghost Array(u64, n) = _,
                      half: Access(values, cells, part = 1/2) = _) { ... };

// data: a local array, with its whole access in scope
count_zero(values = data.pointer);             // takes all that is held, and gives it back
same_cells(a = data.pointer, b = data.pointer);    // one access answers twice: a half each, and both come back
keep_half(values = data.pointer);              // takes a half and keeps it
x = data[0];                               // the half that is left reads
mutable data[0] = 1;                           // error: `data` needs part 1 (LUS4019)
```

A request for part 1 that finds less is LUS4019, with where each part went:
"`data` needs part 1: 1/2 is here, 1/2 went to `keep_half` at line 8".

**Cutting and mending.** Where a request needs it, the checker cuts a token
that covers what is asked, and mends pieces that together cover it, with
nothing written, where 3.1 proves the cover. A request for cells that
nothing held covers is LUS4018.

- **By field.** An access to a record or a variant whose constructor is
  visible is one access for each field in the program, at the same part,
  and the shell (section 2.10). A request at a field cuts it, and a request at
  the record mends it. Asked `.Uninitialized`, it is cut, its fields of class
  `free` forgotten, and mended to `.Uninitialized`.
- **By range and by cell.** An access to an array is cut at an index into two
  ranges, `at_offset(at, from, count = k)`, and one cell is
  `at_cell(at, i)` (section 2.10); 3.1 decides which piece a request falls
  in. Where it cuts, the checker states the laws of addresses and spells the
  content of each piece as section 2.10 says.
- **By part.** An access of part `p` is **split** into two at the same
  address and content whose parts sum to `p`, and two parts are **joined**.
  An `Allocation`, a `Stake`, a `Device` and a `Seen` split and join the
  same way.

An address is a root and its steps: a field, a cell, a range, the bytes of a
cell. A request is answered by the token at a step above, cut down one step
at a time, or by the tokens at the steps below, mended one step at a time.

A step inside a cell asks its content as `.Initialized` of a value. Where it
is not, as `content_at(cells, i)` after a cut, the checker **opens** it: it
decides `Full` of it (section 3.1), from a fact in scope, from `Filled` of
the value the steps reach, or as a cell of an array in hand, and takes the
proof apart with this lemma of the prelude, binding its three results in
front of the statement and casting the access along `same`:

```
public full_content_is_initialized_filled_value = function (T: Type = _, content: Content(T) = _, full: Full(content))
    -> (value: ghost T = _, filled: Filled(value), same: content == .Initialized(value)) { .. };
```

A content that is not known to be full is LUS4005.

A `Device` is cut by field into the `Device`s of the fields in the program,
with no shell, and mended from all of them at one part. A record with no
field in the program is not cut, since its mend would make a `Device` from
nothing. It is cut by range and by cell as an access is.

The pieces of a cut stay in scope with no name, and are mended where the
whole is asked. Mending a record gives back the content of its shell where
each field holds what that content has; otherwise it asks part 1 (section
2.10).

**Opening.** A content, or a `tracked` value whose type leaves one
constructor by its indices (rule 5 of 1.3), is opened for a request where its
constructor is visible and a field of it has the type former asked. A token
in a content is reached by cutting the access by field: every `tracked`
field comes out, scaled by the part of the access (section 2.10), and goes
back where the whole is asked. A `tracked` value is taken apart, as by a
pattern (section 2.6), and its other fields come into scope. Where the
constructor is not visible the request is LUS4022: "the access to the buffer
is inside an `ArrayList`, which only `array_list.lus` opens".

**Building.** A request that no candidate answers is built where its type is
a tuple type or leaves one constructor and that constructor is visible: each
`tracked` field is a request, and each erased field is found as an implicit
binder (section 2.3). This is how the result of a function and the kept part
of a `Trade` are found. A value of class `linear` or `tracked` whose
constructor is not exported is never built, in any file (section 4.1): such
a request is LUS4018. A type whose indices leave several constructors is
neither opened nor built: the program writes the `match` or the constructor.

**An address that is a `match`.** A request whose address is stuck on the
scrutinee of a `match`, directly, through an equation in scope, or through a
token in scope at such an address, is answered under each constructor of
the scrutinee, as in a branch (section 2.6). A scrutinee that is no local
with no definition is first bound with no name. A token whose type names the
scrutinee is cast along the hypothesis of the case. What the cases find is
taken apart in front of the statement by a `match` the checker writes; each
token comes into scope with the type every case gives it, and where the
cases differ, with the `match` of the scrutinee at each argument that
differs, which 3.1 reads as an atom.

```
pick = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64 = _, y: ghost u64 = _,
                 left: Access(first, x, part = _) = _, right: Access(second, y, part = _) = _)
    -> (is_second: Decision(natural(x) < natural(y)),
        larger: Pointer(u64),
        same: Equal(larger, match is_second { .Yes { second } .No { first } }),
        left, right) { ... };

(larger) = pick(first = a.pointer, second = b.pointer);
value = larger.dereference;              // the access is found under each case: that of `b`, or that of `a`
```

**Where paths meet.** A token that the branches of a `match` must leave the
same (section 2.6), or that a loop leaves as it found it (section 2.14), is
asked at the end of each branch and at each `self` and exit. One that
differs is LUS4023, and so is a local with no address from outside that the
body of a loop rebinds.

**What the checker knows of the tokens it holds.** Five facts hold of the
tokens in scope. The checker states each by a call of the `tracked function`
of `memory.lus` that assumes it, which takes the tokens and gives them back
with the fact, right after the binding that brings the token into scope. A
fact is stated once for what it speaks of, in the scope its token comes into,
and not of a token reached only through a path, an access that `thaw` gave,
or a binder held at `ghost`.

| Declared | Of | The fact |
|---|---|---|
| `bounded` | an access | 1. Its part is at most 1: `PartLessOrEqual(part, 1)`. |
| `apart`, `held_ranges_do_not_overlap` | two accesses whose parts sum above 1, on ranges that are not empty | 2. Their ranges are apart: two whole accesses to two cells are at two addresses. |
| `agree` | two accesses at one address | 3. They hold the same content. |
| `below_frozen` | an access and the `Frozen` of its cell | 4. The part is below 1, and the access holds what the `Frozen` says. |
| `placed` | an access | 5. Its address is aligned for its type, is not null, and the cell ends below `2^64` (section 2.10). |

The first four hold of a cell of nonzero size: each declaration takes
`sized: NaturalLess(0, size(T))`.

```
public external bounded: tracked function (T: Type, at: Pointer(T), content: Content(T), part: Part,
                                      sized: 0 < size(T), access: Access(at, content, part = part))
    -> (access, fact: part <= 1);

public external apart: tracked function (
    T: Type = _,
    a: Pointer(T),
    b: Pointer(T),
    x: Content(T) = _,
    y: Content(T) = _,
    p: Part = _,
    q: Part = _,
    above: 1 < p + q = _,
    sized: 0 < size(T) = _,
    left: Access(a, x, part = p),
    right: Access(b, y, part = q),
) -> (left, right, fact: Not(Equal(a, b)));
```

`held_ranges_do_not_overlap` is the fact of two ranges of one array, proved
from `apart`: from `NaturalLess(j, natural_sum(i, m))` follows
`NaturalLessOrEqual(natural_sum(j, k), i)`.

A fact is a hypothesis of a hole only where the hole speaks of what it
speaks of: `placed` where the goal or a hypothesis not stated of a token
mentions `address`, `size`, `align` or `Aligned`; `bounded` and the part of
`below_frozen` where it mentions a `Part` or its operations; the others
everywhere. A goal that holds an unknown speaks of everything. A fact of two
tokens is stated only where a problem of 3.1 or 3.2 names what it speaks of
in each token: the addresses for `apart`, the starts and counts for
`held_ranges_do_not_overlap`, the contents for `agree`. It is not read of
two accesses inside two fields of one record, which are apart by their
paths (section 3.2). A request at an address that nothing ties to a second
token reads no pair.

**`Frozen`.** `Frozen(at, content)` is a fact of class `ghost`: the cell at
`at` holds `content`, and a part of its access is gone for good.

```
public external Frozen: function (T: Type = _, at: Pointer(T), content: Content(T)) -> ghost Type;

public external freeze: tracked function (T: Type = _, at: Pointer(T), content: Content(T) = _, part: Part = _,
                                     access: Access(at, content, part = part) = _)
    -> Frozen(at, content);
```

`memory.freeze` takes any part of an access and gives the `Frozen`. That part
never comes back, so nobody writes, moves out of or ends the cell, and the
fact is copied to any number of readers and threads.

A request for an access that the call gives back as it took it is answered,
where no access answers, by a `Frozen` at that address: `thaw` of
`memory.lus` gives an access of a part below 1, cut as any access, and what
comes back is frozen again. `thaw` asks `Splits(T)` (section 3.7). A
request that changes what it takes is not answered by a `Frozen`
(LUS4018). A string literal has its `Frozen` (section 2.11), and so has
`.pointer` of a constant wherever the address is made (section 2.15).

**Bytes.** An access to a cell is an access to its bytes (section 2.10). The
checker goes between them by four moves of `bytes.lus`:

- `as_bytes` gives, for the whole access at `at`, the access at
  `bytes_of(at)`, holding `content_bytes` of the content. Below part 1 the
  move is `as_full_bytes`, which asks `.Initialized(value)` and
  `Filled(value)`; otherwise it is LUS4019.
- `as_value` gives, for the access at `raw`, the access at `value_at(raw)`.
  It owes `Valid(T, bytes)`, `Kept(T, bytes, part)` (section 3.5) and
  `Aligned(T, raw)`, and the content is `from_bytes(valid)`, which is `value`
  where the bytes are `to_bytes(value)`. A failed `Kept` is LUS3005. `raw`
  may be a range of an array of bytes, cut first.
- `as_uninitialized` gives an empty cell for bytes all `.Uninitialized`, at
  part 1, owing `whole(layout(T))` and `Aligned(T, raw)`. A request that
  asks a cell `.Uninitialized`, a write among them, forgets its bytes first
  and takes this move.
- The way back takes a cell as its bytes by `as_bytes` and
  `bytes_of_value_at_is_itself`, so two cells of two types over the same
  bytes are a union (section 2.10). The checker states
  `bytes_keep_alignment` where it goes to the bytes.

A request at a narrower cell, `retype(U, at)`, is the same move at the first
`size(U)` bytes, by `prefix_is_retype` and `bytes_of_retype_is_prefix`; a
program that does it brings `std.bytes` into scope (LUS4018 otherwise).

**The moves of the checker.** Each thing the checker does to a token is a
call it writes of a `tracked function`, so it is counted as any call, and
what the library assumes of memory is in the types of those declarations
(section 0). The cell of a local, the address of a field, the cut and mend
of a record by field with its `Shell`, and an empty cell of a some-type at
its full type (section 2.10) are built in.

| Declared | What the checker does with it |
|---|---|
| `forget`, `forget_at` | forgets a content of class `free`, in a cell and at an index of an array (section 2.10) |
| `spread`, `gather` | goes between `.Uninitialized` of an array and `[.Uninitialized; n]`, whole access only |
| `split_part`, `join_part` | splits an access by part under `Splits(T)`, and joins two parts |
| `split_allocation`, `join_allocation` | the same for an `Allocation` |
| `split_stake`, `join_stake`, `open_permanent` | the same for a `Stake`, and opens with a `Permanent`; of `invariant.lus` (section 4.8) |
| `split_device`, `join_device`, `cut_device`, `mend_device`, `as_cell_device`, `as_array_device` | the moves of a `Device`; definitions of `device.lus` (section 4.2) |
| `split_seen`, `join_seen` | the same for a `Seen`; of `atomic.lus` (section 4.10) |
| `cut`, `mend` | cuts an access to an array by range, and mends it |
| `as_cell`, `as_array` | goes between an array of one cell and that cell |
| `as_bytes`, `as_full_bytes`, `as_value`, `as_uninitialized` | goes between a cell and its bytes; of `bytes.lus` |
| `freeze`, `thaw` | makes a `Frozen`, and reads through one |
| `bounded`, `apart`, `held_ranges_do_not_overlap`, `agree`, `below_frozen`, `placed` | states the five facts |
| `offset_of_offset`, `cell_of_offset_range_is_shifted_cell` | states two laws of addresses where it cuts (section 2.10); a program calls the third, `offset_whole` |

A move is written in front of the statement whose request asks it, after
the calls bound in front of the statement that gave the tokens it moves. A
statement moves a token of an array once at one place: two requests of one
statement that would need it moved twice ask cells in common, and the second
has the error it has with no move, with a note that says so.

### 4.7 Traits and instances

A trait is a `type` with one constructor, over the type it constrains. Its
relations and laws are fields of class `ghost`, left out and found; its
operations are fields of function type; a type it fixes is a field whose
type is a sort. An **instance** is a value of the trait. Two instances at
one type are two values, and the call says which one runs: there is no
coherence rule and no instance search.

**The traits of operations.** The prelude declares one trait for each
operation:

```
public Order = ghost type (T: Type) {
    public Order(
        Less: function (a: T, b: T) -> proposition Type,
        LessOrEqual: function (a: T, b: T) -> proposition Type = function (a, b) { Not(Less(b, a)) },
        irreflexive: function (a: T, less: Less(a, a)) -> Empty,
        transitive: function (a: T, b: T, c: T, ab: Less(a, b), bc: Less(b, c)) -> Less(a, c),
        trichotomy: ghost function (a: T, b: T) -> Comparison(Less(a, b), a == b, Less(b, a)),
        to_less_or_equal: function (a: T, b: T, no_less: Not(Less(b, a))) -> LessOrEqual(a, b),
        from_less_or_equal: function (a: T, b: T, at_most: LessOrEqual(a, b)) -> Not(Less(b, a)),
    ),
};

public DecidableOrder = free type (T: free Type) {
    public DecidableOrder(
        order: Order(T),
        decide: function (a: T, b: T) -> Comparison(order.Less(a, b), a == b, order.Less(b, a)),
    ),
};

public DecidableEquality = free type (T: free Type) {
    public DecidableEquality(decide: function (a: T, b: T) -> Decision(a == b)),
};

public Addition = type (T: Type) {
    public Addition(
        Owes: function (a: T, b: T) -> ghost Type = function (a, b) { Unit },
        sum: function (a: T, b: T, owes: Owes(a, b) = _) -> T,
    ),
};
```

- A relation field writes `-> proposition Type` (section 1.5). A trait with
  an operation that runs is `free type`: in the program it is its code
  addresses.
- `trichotomy` says which of the three holds, with its proof, and computes,
  so a proof splits on two values with no classical module. `Comparison` of
  the prelude is its answer, a `free type` whose tag runs.
- `decide` of `DecidableOrder` takes no token, so it is a term: it runs
  under `constant`, stands in a type, and a proof may call it.
- `Subtraction`, `Multiplication`, `Division` and `Remainder` have the shape
  of `Addition`, with `difference`, `product`, `quotient` and `remainder`.
  The class of a field is computed at the instance (rule 2 of 1.3): the
  `sum` of `Addition(Natural)` is erased and that of `Addition(u64)` runs.
- `PartialOrder` of the prelude is an order that is not total, with
  `LessOrEqual` defaulting to `Or(Less(a, b), a == b)`.

A law that an instance writes `_` is a hole, decided by 3.1 under its
parameters.

**The table.** For a number of the language the checker has a fixed table
of instances, as it has a table of operators (section 2.12):

| Number | Traits the table gives | Instances |
|---|---|---|
| `Natural`, `Integer` | `Order`, and the five traits of arithmetic | `order_of_natural`, `addition_of_natural`, …, `remainder_of_integer` of the prelude |
| `Part` | `Order`, `Addition`, `Multiplication` | `order_of_part`, `addition_of_part`, `multiplication_of_part` of `memory.lus` |
| the eight integer types | `DecidableOrder` and the `Order` inside it, `DecidableEquality`, and the five traits of arithmetic | `order_of_fixed_integer`, `decidable_order_of_fixed_integer`, `decidable_equality_of_fixed_integer`, `addition_of_fixed_integer`, `subtraction_of_fixed_integer`, `multiplication_of_fixed_integer`, `division_of_fixed_integer`, `remainder_of_fixed_integer` of `fixed_integers.lus` |
| `f32`, `f64` | `Addition`, `Subtraction`, `Multiplication`, `Division` | `addition_of_float`, `subtraction_of_float`, `multiplication_of_float`, `division_of_float` of `floats.lus` |
| `Pointer(T)` | none: its `==` decides the equality of two numbers | |

- At `Natural`, `Integer` and `Part` an instance is a constant. At the
  integer types it is a function of the keys `sign` and `width`, and at the
  floats of `precision`; the table applies it to the keys of the type,
  closed or open.
- Each instance owes what its operator owes (section 2.12). At an integer
  type `Less` and `LessOrEqual` are those of the numbers, and `decide` is at
  most two comparisons.
- The table fills a binder whose type is one of these traits at a number of
  the table, a key or an erased binder, after unification and before a
  default; where the number is still open, at the end of the definition.
  Elsewhere the binder is given or takes its default. A trait a program
  declares is never filled by the table.

**A function of a trait** takes the instance as a key, `decidable_order:
constant DecidableOrder(T)` (section 2.15). It is compiled once per instance,
and every call through a field of it is direct. The prelude has one for each
operation, `Less`, `LessOrEqual`, `sum`, `difference`, `product`,
`quotient`, `remainder`, and `minimum` and `maximum` over a
`DecidableOrder`:

```
public Less = function (T: Type = _, order: constant Order(T) = _, a: T, b: T) -> proposition Type { order.Less(a, b) };

public minimum = function (T: free Type = _, decidable_order: constant DecidableOrder(T) = _, a: T, b: T) -> T {
    match decidable_order.decide(a, b) {
        .Less { a }
        .Equal { a }
        .Greater { b }
    }
};
```

Where the table fills the instance, each is the operation of the number:
`Less(i, count)` is `i < count`, and `minimum` at an integer type is one
`min` instruction, whose equation a tuple pattern names, `(minimum = m, same
= e) = minimum(a = x, b = y);`. An instance the program passes is read by its
field, `order.Less(a, b)`. The binder names of a field's type are what a call
through it writes.

`orders` and `decidable_orders` of `std` build instances from instances
(`list`, `pair`, `by_key`, `reversed`, `from`, `equality`, `partial`), each
proving its laws from those of its parts; what they give at a key is a value
form, usable as an instance (section 2.15). A comparison that reads through
addresses takes tokens, so it is an action (section 4.5) and runs in code
only; the prelude names its type `InPlaceDecider(T, order)`.

**A trait with a type in it.** `Allocator` chooses the type of its
instances, `Instance`, and three formers over one: `State(instance)`, what a
program holds to reach it, `Owned(instance, at, part)`, the right to free a
cell it gave, and `Fits(T)`, what it asks of the type of a cell. Its
operations have the types of the externals of section 4.2 with these in the
place of `Heap`, `Allocation` and `Unit`:

```
public Allocator = free type {
    public Allocator(
        Instance: ghost Type,
        State: function (instance: Instance) -> linear Type,
        Owned: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part) -> tracked Type,
        Fits: function (T: Type) -> ghost Type,
        allocate: function (T: linear Type, instance: Instance, state: State(instance), fits: Fits(T))
            -> (
                state,
                made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Owned(instance, at, 1))),
            ),
        allocate_array: ...,
        resize: ...,
        deallocate: function (
            T: linear Type = _,
            instance: Instance,
            state: State(instance),
            at: Pointer(T),
            access: Access(at, .Uninitialized) = _,
            allocation: Owned(instance, at, 1) = _,
        ) -> (state),
        deallocate_array: ...,
        split: tracked function (
            instance: Instance,
            T: Type,
            at: Pointer(T),
            p: Part,
            q: Part,
            allocation: Owned(instance, at, p + q),
        ) -> (left: Owned(instance, at, p), right: Owned(instance, at, q)),
        join: ...,
        leak: tracked function (instance: Instance, T: Type, at: Pointer(T), part: Part, allocation: Owned(instance, at, part)),
        plain: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part, plain: NoMask(T))
            -> NoMask(Owned(instance, at, part)) = _,
        objective: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part) -> Objective(Owned(instance, at, part)) = _,
        shallow: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part)
            -> depth(Owned(instance, at, part)) < .Successor(depth(T)) = _,
        objective_instance: Objective(Instance) = _,
        home: function (here: Unit) -> Instance,
    ),
};

public malloc: Allocator = .Allocator(
    Instance = Name,
    State = HeapState,
    Owned = HeapAllocation,
    Fits = HeapFits,
    allocate,
    allocate_array,
    resize = resize_array,
    deallocate,
    deallocate_array,
    split = heap_split,
    join = heap_join,
    leak = heap_leak,
    home = function (here) { heap_instance },
);
```

- `malloc` is a value form, a constructor applied to names, so it is no
  action: `memory.malloc.Owned` reduces in a type, and a type that takes an
  instance stands in a type (rule 6 of 1.3).
- A state is of class `linear`; `malloc`'s is a `Heap`, a token, which
  stands where `linear Type` is asked (rule 2 of 1.3). A binder `state:
  A.State(instance)` with `A: constant Allocator` is a token or a value by
  the key a call fixes: a token is found where the call ends (section 2.3),
  and a value is written.
- `home` gives the instance where a type names none. `plain`, `objective`,
  `shallow` and `objective_instance` are laws, which an instance leaves out
  and a hole decides.
- `Owned` has a part, and `split` and `join` are its moves, so `Splits` holds
  of it (section 3.7). The `Owned` of two allocators are two formers, and a
  token over another keeps its constructor private (section 4.1).

A type may take an instance as a parameter with a default, and the instance
is then in its type at no cost: `ArrayList(T, items, A: Allocator =
memory.malloc, instance: A.Instance = A.home(.Unit))`. A function that
mentions `A` only in types takes it erased, `A: ghost Allocator`; one that
calls through it takes it as a key, `A: constant Allocator`, so the calls
are direct. `A.State(instance)` does not determine `A`, which takes its
default or is given by name.

**A trait with a token for each value.** Where each value of the type has a
right of its own, as each open file of `Stream(Descriptor)` of
`stream.lus`, a field of the trait gives the type of that right,
`Open: function (stream: T, waits: Waits) -> tracked Type`, found from the
type of the operations, and each operation takes the right of its value and
gives it back. A call through a field of the key stands in a type (rule 6 of
1.3).

### 4.8 Invariants

An invariant is a content that several holders share, each of whom opens it
for a moment. `invariant.lus` declares its types:

```
public external ThreadId: ghost Type;
public external first: ThreadId;

public Kind = ghost type {
    public Atomic,
    public Local(thread: ThreadId),
    public Sequential(cells: List(Pointer(u64))),
};

public external Invariant: function (name: Name, P: tracked Type, kind: Kind, level: Natural) -> ghost Type;
public external Stake:     function (name: Name, part: Part) -> tracked Type;
public external Permanent: function (name: Name) -> ghost Type;

public Bound = ghost type {
    public Top,
    public At(level: Natural),
};

public Below = function (level: Natural, bound: Bound) -> proposition Type {
    match bound {
        .Top { Unit }
        .At(b) { level < b }
    }
};

public external Mask:      function (thread: ThreadId, bound: Bound) -> tracked Type;
public external Opened:    function (name: Name, kind: Kind, thread: ThreadId, bound: Bound) -> tracked Type;
```

- `Invariant(name, P, kind, level)` is a fact: the invariant `name` holds a
  content of type `P`, tokens and facts with no bytes, at the lowest level of
  section 1.4: a content that holds a type, at any depth, is LUS2006.
- `Kind` says who opens it: `.Atomic`, any thread, around one atomic
  instruction; `.Local(thread)`, that thread only, across any number of
  instructions; `.Sequential(cells)`, any thread, around one instruction
  over a sequential cell at one of `cells`. The content of an `.Atomic` or
  `.Sequential` invariant is objective (section 3.8); what is not goes in
  under a stamp, `At(Q, v)` (section 4.10).
- `Stake(name, part)` is the right to cancel the invariant: any part opens
  it, and the whole one cancels it.
- `Permanent(name)` is a fact: the invariant lasts for ever.
- `Mask(thread, bound)` is the right of a thread to open the invariants whose
  level is below `bound`. `.Top` is above every level. A `ThreadId` is
  erased and nobody builds one; `first` runs `main`.
- `Opened(name, kind, thread, bound)` is the token of an open invariant. It
  records the `Mask` that its `open` took.

**The five moves.** Five tracked functions make, open, close and end an
invariant:

```
public Owed = function (kind: Kind, Q: ghost Type) -> ghost Type {
    match kind {
        .Atomic { Q }
        .Local(_) { Unit }
        .Sequential(_) { Q }
    }
};

public Runs = function (kind: Kind, thread: ThreadId) -> proposition Type {
    match kind {
        .Atomic { Unit }
        .Local(owner) { owner == thread }
        .Sequential(_) { Unit }
    }
};

public external create: tracked function (
    P: function (name: Name) -> tracked Type, Left: function (name: Name) -> tracked Type,
    Kept: tracked Type = _,
    kind: Kind, level: Natural = _, thread: ThreadId = _, bound: Bound = _,
    deep: function (name: Name) -> depth(P(name)) < level = _,
    plain: function (name: Name) -> NoMask(P(name)) = _, above: Below(level, bound) = _,
    runs: Runs(kind, thread) = _,
    objective: Owed(kind, function (name: Name) -> Objective(P(name))) = _,
    kept: Kept = _,
    fill: tracked function (name: Name = _, stake: Stake(name, 1) = _, kept: Kept = _)
        -> (inside: P(name) = _, left: Left(name) = _),
    mask: Mask(thread, bound) = _,
) -> (name: Name, handle: Invariant(name, P(name), kind, level), left: Left(name), mask);

public external open: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                   thread: ThreadId = _, bound: Bound = _,
                                   handle: Invariant(name, P, kind, level), above: Below(level, bound) = _,
                                   runs: Runs(kind, thread) = _,
                                   stake: Stake(name, _) = _, mask: Mask(thread, bound) = _)
    -> (inside: P, opened: Opened(name, kind, thread, bound), stake, mask: Mask(thread, .At(level)));

public external close: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                    thread: ThreadId = _, bound: Bound = _,
                                    handle: Invariant(name, P, kind, level),
                                    objective: Owed(kind, Objective(P)) = _,
                                    opened: Opened(name, kind, thread, bound) = _,
                                    inside: P = _, mask: Mask(thread, .At(level)) = _)
    -> (mask: Mask(thread, bound));

public external cancel: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                     thread: ThreadId = _, bound: Bound = _,
                                     handle: Invariant(name, P, kind, level), above: Below(level, bound) = _,
                                     runs: Runs(kind, thread) = _,
                                     stake: Stake(name, 1) = _, mask: Mask(thread, bound) = _)
    -> (inside: P, mask);

public external make_permanent: tracked function (name: Name = _, stake: Stake(name, 1) = _) -> Permanent(name);
```

- `create` takes the content as a family over the new name. `fill`, a lambda
  for a tracked function type, makes it from the kept part, found as that of
  a `Trade` is (section 4.9), with the whole `Stake` in hand, and gives what
  it does not put in as `left`. A call writes `P`, `Left`, `kind`, `level`
  and `fill`.
- `objective` is owed of the content of an `.Atomic` or `.Sequential`
  invariant and is `Unit` for `.Local`; `runs` is `Unit` except for
  `.Local(owner)`, where it is `Equal(owner, thread)`, so a local invariant
  is used only with the `Mask` of its thread. Both are decided by the
  checker, and a `Unit` is left out.
- `open` takes any part of the `Stake`, which it gives back, and a `Mask`
  whose bound is above the level; it gives the content, an `Opened` and the
  `Mask` at `.At(level)`. Where no `Stake` answers, a `Permanent` of the name
  does, by `open_permanent`, a move of the checker (section 4.6). `close`
  takes the content back, of the type `P` of the fact, and gives the `Mask`
  that the `Opened` records.
- `cancel` takes the whole `Stake` and gives the content for good.
  `make_permanent` takes the whole `Stake` and gives `Permanent(name)`.

```
public external open_permanent: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                             thread: ThreadId = _, bound: Bound = _,
                                             handle: Invariant(name, P, kind, level), above: Below(level, bound) = _,
                                             runs: Runs(kind, thread) = _,
                                             permanent: Permanent(name), mask: Mask(thread, bound) = _)
    -> (inside: P, opened: Opened(name, kind, thread, bound), mask: Mask(thread, .At(level)));

public external split_stake: tracked function (
    name: Name = _,
    p: Part,
    q: Part,
    stake: Stake(name, p + q),
) -> (left: Stake(name, p), right: Stake(name, q));
public external join_stake: tracked function (
    name: Name = _,
    p: Part = _,
    q: Part = _,
    left: Stake(name, p),
    right: Stake(name, q),
) -> (stake: Stake(name, p + q));
```

**Levels.** `create` owes `NaturalLess(depth(P(name)), level)` at every name,
decided by looking at `P` (section 3.6, LUS3006), so a content reaches only
masks below its level, and there is no later modality. `open` gives the
`Mask` at the level, so two invariants of one level are never open together,
an open invariant is not opened or cancelled again, and invariants open from
the higher level to the lower. An `Invariant` is a fact and reaches no
`Mask`, so a content may hold the fact of any invariant, its own included.

**An atomic invariant.** While the `Opened` of an `.Atomic` or a `.Sequential`
invariant, or of a kind not known, is held, nothing runs but one atomic instruction (section
4.10), `prophecy.resolve` (section 4.9), and these, which are no
instruction: calls of tracked and erased functions, constructors,
statements on erased or tracked values, a binding with a pattern that one
constructor fits, a list literal, and the address of a local or of a field.
Any other call that runs, a `match` on a value in the program, a loop, a
read or a write of a cell, the frame of a local cell, and a machine
operation, `old + 1`, are LUS4024, which names the statement and where the
`Opened` held there was given. The rule holds from the call that gives the
`Opened` to the call that takes it, at each statement.

One count of instructions covers every such `Opened` held, nested ones
included. Only tracked functions pass one on: a call that runs and takes or
gives one, and the declaration of such a function, are LUS4024.

**A sequential invariant.** While the `Opened` of a `.Sequential(cells)`
invariant is held, its one instruction is `sequential_load`,
`sequential_store`, `sequential_compare_exchange` or
`sequential_read_modify_write` (section 4.10) at an `at` that is one of
`cells` by reduction, and of each such `Opened` held. Any other instruction
there is LUS4029. A kind that is not written `.Sequential(cells)` follows the
rule of `.Atomic`.

**A local invariant.** The `Opened` of a `.Local` invariant is held across
any number of instructions, and its content is any content. An `.Atomic`
invariant of a lower level may be opened inside it.

**Masks.** `Mask`, `Opened` and `Blocking` (section 4.2) are of the thread
that holds them, and are never stored: no field of a `type`, state given to
`spawn`, content of an invariant or kept part of a `Trade` has a type that
mentions one (LUS4025).
A type mentions one where the walk of section 3.6 meets one, except inside a
function type, the `Give` and `Get` of a `Trade`, and a type of class
`ghost`; a `match` that does not reduce is read branch by branch. `NoMask(S)`
of the prelude is that judgment as a goal form, decided by looking, as
`Splits` and `Objective` are (sections 3.7 and 3.8); on a type variable, a
fact `NoMask(X)` in scope answers it.

```
public external NoMask: function (S: Type) -> ghost Type;
```

A thread has one `Mask`, at `.Top` while every invariant of it is closed.
`main` holds that of the first thread, and `run` of `spawn` that of its
thread. No function makes or ends one.

### 4.9 Ghost state

Ghost state is a token that stands for no memory: a count of handles, the
state of a protocol, a promise. `logical.lus` builds every kind of it from
one former over an algebra:

```
public Algebra = ghost type (M: ghost Type) {
    public Algebra(
        join: function (a: M, b: M) -> M,
        Valid: function (a: M) -> ghost Type,
        core: function (a: M) -> M,
        core_more: function (a: M, b: M) -> M,
        associative: function (a: M, b: M, c: M) -> join(join(a, b), c) == join(a, join(b, c)),
        commutative: function (a: M, b: M) -> join(a, b) == join(b, a),
        valid_part: function (a: M, b: M, valid: Valid(join(a, b))) -> Valid(a),
        core_left: function (a: M) -> join(core(a), a) == a,
        core_twice: function (a: M) -> core(core(a)) == core(a),
        core_grows: function (a: M, b: M) -> core(join(a, b)) == join(core(a), core_more(a, b)),
    ),
};

public external Name: ghost Type;
public external Own: function (M: ghost Type = _, algebra: Algebra(M), name: Name, value: M) -> tracked Type;
```

`join` is what two holders hold between them, `Valid` which values may be
held, and `core` the part of a value that is copied. `Own(algebra, name,
value)` is a token: its holder holds `value` of the ghost state `name`. It
is objective (section 3.8). A `Name` is erased, and nobody builds one. These
six tracked functions are all that is assumed of ghost state:

```
public external make: tracked function (M: ghost Type = _, algebra: Algebra(M), value: M = _,
                                   valid: algebra.Valid(value) = _)
    -> (name: Name, own: Own(algebra, name, value));

public external cut: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, a: M = _, b: M = _,
                                  own: Own(algebra, name, algebra.join(a, b)) = _)
    -> (left: Own(algebra, name, a), right: Own(algebra, name, b));

public external join: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, a: M = _, b: M = _,
                                   left: Own(algebra, name, a), right: Own(algebra, name, b))
    -> (own: Own(algebra, name, algebra.join(a, b)));

public external valid: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, value: M = _,
                                    objective: Objective(algebra.Valid(value)) = _,
                                    own: Own(algebra, name, value))
    -> (own, fact: algebra.Valid(value));

public external update: tracked function (
    M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, a: M = _, b: M = _,
    framed: function (frame: M, valid: algebra.Valid(algebra.join(a, frame)))
        -> algebra.Valid(algebra.join(b, frame)),
    own: Own(algebra, name, a) = _,
) -> (own: Own(algebra, name, b));

public external forget: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, value: M = _,
                                     own: Own(algebra, name, value));
```

- `make` makes a new name with the `Own` of a valid value.
- `cut` and `join` go between an `Own` of a join and the `Own` of each side.
  A call of `cut` writes `a` and `b`: nothing is found under a field applied
  (section 2.3).
- `valid` gives the fact that the value held is valid, and owes that the
  fact is objective, since an `Own` goes to any thread.
- `update` changes `a` into `b` where whatever is valid with `a` is valid
  with `b`, so what the other holders have stays valid.
- `forget` ends an `Own`; nothing else does.

The rest of `logical.lus` is defined on these and assumes nothing: `copy`,
which cuts the core from a value; `Law(S)`, a state machine whose pieces
join, with its invariant and its steps, and its `Token`, `start`, `step` and
`duplicate`; the kinds of a field, `Variable`, counters, `Agreed`,
`AtLeast`; and `Map(K, F)`, a canonical binary trie keyed through `Key(K)`,
with its joins and lemmas.

**Prophecies.** `prophecy.lus` declares a token for the values that the
program has not read yet, in order:

```
public external Prophecy: function (V: Type = _, name: Name, values: List(V)) -> tracked Type;

public external new: tracked function (V: Type)
    -> (name: Name, values: List(V), prophecy: Prophecy(name, values));

public external resolve: function (
    V: free Type = _,
    name: Name = _,
    values: List(V) = _,
    value: V,
    filled: Filled(value) = _,
    valid: Valid(V, to_bytes(value)) = _,
    prophecy: Prophecy(name, values) = _,
) -> (rest: List(V), same: values == .Prepend(value, rest), prophecy: Prophecy(name, rest));

public external end: tracked function (V: Type = _, name: Name = _, values: List(V) = _,
                                  prophecy: Prophecy(name, values) = _);
```

- `new` makes a new name and a list of which nothing is known.
- `resolve` takes a `value` in the program and gives that the list is
  `value` and then `rest`. It runs and is no instruction (section 5), so it
  stands beside the one instruction of an open atomic invariant (section
  4.8). It asks `filled` and `valid`, since the run sees the bytes of
  `value` and nothing else (sections 3.1 and 3.5).
- A prophecy is resolved with a value that runs, or with an erased value
  that reads no prophecy. The library resolves only with values that run,
  by `resolve` or by an atomic external whose signature does what `resolve`
  does.
- A `Prophecy` has no part: an access whose content holds one is not split
  (section 3.7). It is objective.

**`Trade`.** A `Trade(Give, Get, bound)` of `trade.lus` is a token: whoever
gives a `Give` gets a `Get`, once.

```
public external Trade: function (Give: tracked Type, Get: tracked Type, bound: Natural = 0) -> tracked Type;

public external make: tracked function (Give: tracked Type, Get: tracked Type, bound: Natural = 0,
                                   Kept: tracked Type = _, shallow: depth(Kept) < .Successor(bound) = _,
                                   plain: NoMask(Kept) = _, kept: Kept = _,
                                   step: tracked function (kept: Kept = _, give: Give = _) -> (get: Get = _))
    -> (trade: Trade(Give, Get, bound = bound));

public external use: tracked function (Give: tracked Type = _, Get: tracked Type = _, bound: Natural = _,
                                  trade: Trade(Give, Get, bound = bound) = _, give: Give = _)
    -> (get: Get);
```

- `make` takes a kept part of depth at most `bound`, `shallow` (section 3.6),
  that mentions no `Mask` (section 4.8), and a lambda `step` from the kept
  part and a `Give` to a `Get`. The kept part is found, and built field by
  field where `Kept` is a tuple type (section 4.6).
- A call may leave `Kept` out: it is then the tuple of the tokens of the
  scope around the call that the body of `step` uses, in the order the body
  first uses them. The lambda captures no token: it is handed them.
- `use` takes the `Trade` and a `Give` and gives the `Get`.
- A `Trade` has no constructor and no part, and its type does not name
  `Kept`, so it stays at the level of its `Give`, `Get` and `bound` (section
  1.4) and can be held by an invariant.

`lend` of `array_list.lus`, which gives the access to one element with the
`Trade` that gives the access to the vector back for it, is the model of its
use. `AtomicUpdate` of `trade.lus` is a definition over a `Trade`.

### 4.10 Atomics

An atomic cell is a cell of a `u64` that several threads read and write at
once, each with one instruction. `atomic.lus` declares the instructions,
each an instruction of the backend's table (section 5), and the tokens that
say what a thread may do with such a cell and what it knows of it.

**Orders.** An instruction takes a memory order, a key (section 2.15) closed
at every call, which chooses the instruction:

```
public MemoryOrder = ghost type { public Relaxed, public Acquire, public Release, public AcquireRelease, public Sequential };
```

| Instruction | What runs | Its orders |
|---|---|---|
| `atomic.load(at, order)` | a load, which gives the value of some write | `.Relaxed`, `.Acquire`, `.Sequential` |
| `atomic.store(at, value, order)` | a store | `.Relaxed`, `.Release`, `.Sequential` |
| `atomic.compare_exchange(at, expected, desired, success, failure)` | a compare and exchange, with an order for each outcome; it gives the value that was there, and whether it is the one expected | `success`: any order; `failure`: `.Relaxed`, `.Acquire`, `.Sequential` |
| `atomic.read_modify_write(at, by, operation, order)` | an update in place by `operation`; it gives the value that was there | any order |
| `atomic.fence(order)` | a fence | `.Acquire`, `.Release`, `.Sequential` |

Another order is LUS4026. `.Sequential` gives what `.Acquire` gives of a
read and what `.Release` gives of a write.

```
public Reads = function (order: MemoryOrder) -> Bool {
    match order { .Relaxed { .No } .Release { .No } .Acquire { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};
public Writes = function (order: MemoryOrder) -> Bool {
    match order { .Relaxed { .No } .Acquire { .No } .Release { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};
```

**Views.** A **view** is a set of writes: the map from a location to the
time of the last write seen there. What a thread **has seen** is a view that
only grows, and a token that is not objective (section 3.8) is true of what
its thread has seen.

```
public Stamp = ghost type { Stamp(at: Natural, time: Natural) };
public View = ghost type { View(stamps: List(Stamp)) };
public time_at = function (v: View, at: Natural) -> Natural { .. };
public none: View = .View(.Nil);
public join = function (a: View, b: View) -> View { .View(append(a.stamps, b.stamps)) };
public ViewLessOrEqual = proposition type (a: View, b: View) {
    public ViewLessOrEqual(at_each: function (at: Natural) -> time_at(a, at) <= time_at(b, at)),
};

public external In: function (v: View) -> ghost Type;
public external Acquires: function (v: View, thread: ThreadId) -> ghost Type;
public external Releases: function (v: View, thread: ThreadId) -> ghost Type;
public external At: function (P: tracked Type, v: View) -> tracked Type;
public Pending = function (P: tracked Type, thread: ThreadId) -> tracked Type {
    (v: View, will: Acquires(v, thread), kept: At(P, v))
};
public Released = function (P: tracked Type, thread: ThreadId) -> tracked Type {
    (v: View, did: Releases(v, thread), kept: At(P, v))
};
```

| | |
|---|---|
| `In(v)` | a fact of the thread that holds it: it has seen `v` |
| `ViewLessOrEqual(a, b)` | a fact: every write of `a` is in `b` |
| `At(P, v)` | a token: `P` as a thread that has seen `v` holds it. It is objective, whatever `P` is |
| `Acquires(v, thread)` | a fact: the thread will have seen `v` once it acquires |
| `Releases(v, thread)` | a fact: the thread has released `v` |
| `Pending(P, thread)` | `P` under a view the thread will have seen once it acquires |
| `Released(P, thread)` | `P` under a view the thread has released |

The constructors of `Stamp` and `View` are not exported. `In`,
`ViewLessOrEqual`, `Acquires` and `Releases` are propositions of a call,
answered by a hypothesis in scope (section 2.3). Each fact of a thread is
monotone in its views, and a fact of a thread that the library adds must be
too; none is a proposition (rule 4 of 1.3). What is assumed of views is
these tracked functions:

```
public external in_none: tracked function () -> (saw: In(none));
public external in_mono: tracked function (a: View = _, b: View = _, less_or_equal: ViewLessOrEqual(a, b) = _, saw: In(b) = _) -> (saw: In(a));
public external in_join: tracked function (a: View = _, b: View = _, left: In(a) = _, right: In(b) = _) -> (saw: In(join(a, b)));

public external at_introduction: tracked function (P: tracked Type, held: P = _) -> (v: View, saw: In(v), kept: At(P, v));
public external at_elimination: tracked function (P: tracked Type = _, v: View = _, saw: In(v) = _, kept: At(P, v) = _) -> (held: P);
public external at_mono: tracked function (P: tracked Type = _, a: View = _, b: View = _, less_or_equal: ViewLessOrEqual(a, b) = _, kept: At(P, a) = _)
    -> (kept: At(P, b));
public external at_pair: tracked function (P: tracked Type = _, Q: tracked Type = _, v: View = _, left: At(P, v), right: At(Q, v))
    -> (kept: At((left: P, right: Q), v));
public external at_unpair: tracked function (P: tracked Type = _, Q: tracked Type = _, v: View = _, kept: At((left: P, right: Q), v) = _)
    -> (left: At(P, v), right: At(Q, v));
public external at_plain: tracked function (P: tracked Type, v: View = _, objective: Objective(P) = _, held: P = _)
    -> (kept: At(P, v));
public external at_objective: tracked function (P: tracked Type = _, v: View = _, objective: Objective(P) = _, kept: At(P, v))
    -> (held: P);
public external at_step: tracked function (P: tracked Type = _, Q: tracked Type = _, v: View = _, kept: At(P, v) = _,
                                      step: tracked function (held: P = _) -> (got: Q))
    -> (kept: At(Q, v));

public external acquires_join: tracked function (a: View, b: View, thread: ThreadId,
                                            left: Acquires(a, thread) = _, right: Acquires(b, thread) = _)
    -> (will: Acquires(join(a, b), thread));
public external releases_join: tracked function (a: View, b: View, thread: ThreadId,
                                            left: Releases(a, thread) = _, right: Releases(b, thread) = _)
    -> (did: Releases(join(a, b), thread));
public external acquires_none: tracked function (thread: ThreadId) -> (will: Acquires(none, thread));
public external released_none: tracked function (thread: ThreadId) -> (did: Releases(none, thread));
public external releases_in: tracked function (v: View, thread: ThreadId, bound: Bound,
                                          did: Releases(v, thread) = _, mask: Mask(thread, bound) = _)
    -> (saw: In(v), mask);
```

The laws of `ViewLessOrEqual` and the moves of `Pending` and `Released`,
`pending_at`, `pending_objective`, `pending_pair`, `pending_unpair`,
`released_at`, `released_view`, `released_objective`, `released_pair` and
`released_unpair`, are proved from these. A `Pending` or a `Released` is a
tuple, found whole or built from its fields (section 4.6).

**The thread that runs.** Every instruction, and `releases_in`, takes the
`Mask` of its thread at any bound and gives it back. A thread holds one
`Mask` (section 4.8), so the `thread` in the types of a call is the thread
that runs it.

**The fences.**

```
public external fence: function (
    order: constant MemoryOrder,
    P: tracked Type = Unit, Q: tracked Type = Unit, thread: ThreadId = _, bound: Bound = _,
    pending: tracked match Reads(order) { .Yes { Pending(P, thread) } .No { Unit } },
    held: tracked match Writes(order) { .Yes { Q } .No { Unit } } = _,
    mask: Mask(thread, bound) = _,
) -> (got: tracked match Reads(order) { .Yes { P } .No { Unit } },
      released: tracked match Writes(order) { .Yes { Released(Q, thread) } .No { Unit } },
      mask);
```

`fence(.Acquire)` makes one `Pending` the thread's, `fence(.Release)`
releases what the thread holds, and `fence(.Sequential)` does both. At a
call each `match` is one branch, and a branch that is `Unit` is left out and
not given (sections 1.2 and 2.3).

**An atomic cell.** An atomic cell is made from the whole access to a cell
of a `u64`, and gives it back:

```
public Phase = ghost type { public Open, public Held, public Final };

public Write = ghost type { Write(stamp: Stamp, seen: View) };
public view = function (w: Write) -> View { w.seen };

public external Cell: function (at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase,
                           value: u64, w: Write) -> tracked Type;
public external Seen: function (at: Pointer(u64), id: Name, part: Part) -> tracked Type;
public external Turn: function (at: Pointer(u64), id: Name, w: Write) -> tracked Type;
public external Wrote: function (id: Name, w: Write, value: u64) -> ghost Type;

public TurnOf = function (at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase,
                       value: u64, w: Write) -> tracked Type {
    match rule(value) { .Held { Turn(at, id, w) } .Open { Unit } .Final { Unit } }
};

public external share: tracked function (
    at: Pointer(u64), value: ghost u64 = _, rule: function (value: u64) -> Phase, P: tracked Type,
    access: Access(at, value) = _, publish: P = _,
) -> (id: Name, w: Write, cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
      saw: In(view(w)), publishing_appends_message_to_chain: At(P, view(w)), wrote: Wrote(id, w, value),
      turn: TurnOf(at, id, rule, value, w));

public external unshare: tracked function (
    at: Pointer(u64), id: Name = _, rule: function (value: u64) -> Phase = _, value: ghost u64 = _, w: Write = _,
    cell: Cell(at, id, rule, value, w) = _, seen: Seen(at, id, 1) = _,
) -> (access: Access(at, value));

public external split_seen: tracked function (
    at: Pointer(u64),
    id: Name = _,
    p: Part,
    q: Part,
    seen: Seen(at, id, p + q),
) -> (left: Seen(at, id, p), right: Seen(at, id, q));
public external join_seen: tracked function (
    at: Pointer(u64),
    id: Name = _,
    p: Part = _,
    q: Part = _,
    left: Seen(at, id, p),
    right: Seen(at, id, q),
) -> (seen: Seen(at, id, p + q));

public external whole_seen: tracked function (
    at: Pointer(u64), id: Name = _, rule: function (value: u64) -> Phase = _, value: ghost u64 = _, w: Write = _,
    cell: Cell(at, id, rule, value, w) = _, seen: Seen(at, id, 1) = _,
) -> (cell, seen, saw: In(view(w)));

public external wrote_last: tracked function (
    at: Pointer(u64),
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    got: ghost u64 = _,
    cell: Cell(at, id, rule, value, w) = _,
    wrote: Wrote(id, r, got) = _,
) -> (
    cell,
    fact: function (final: rule(got) == .Final) -> (same: r == w, value: got == value),
);

public external turn_last: tracked function (
    at: Pointer(u64),
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    cell: Cell(at, id, rule, value, w) = _,
    turn: Turn(at, id, r) = _,
) -> (cell, turn, same: r == w, held: rule(value) == .Held);
```

- `Cell(at, id, rule, value, w)`: the cell is atomic, and its last write `w`
  wrote `value`, its **state**. It is objective, and is what an invariant
  holds of a shared cell. `view(w)` is what the writer had seen, as far as
  its order says.
- `Seen(at, id, part)`, with a part: the thread has seen the cell and every
  access made through this part. Every instruction takes a part of it. It is
  not objective.
- `Turn(at, id, w)`: `w` is the last write, its thread has seen it, and
  nobody else writes next. It is not objective.
- `Wrote(id, w, value)`, an objective fact: the write `w` wrote `value`.
- After `share` no access to the cell is left, so only the instructions
  below touch it. `unshare` gives the access back with the state; the whole
  `Seen` has seen the last write (`whole_seen`).

**The rule of a cell.** `rule` gives each value a **phase**, which says who
writes next:

| Phase | Who writes next |
|---|---|
| `.Open` | any thread, by a compare and exchange that expects this value, or by a read-modify-write where no value of the rule is `.Held` |
| `.Held` | the holder of the `Turn`, by a store. A write that leaves a `.Held` value gives the `Turn` to its thread: `TurnOf` |
| `.Final` | nobody |

So a cell has one state, the value of its last write. A store without the
`Turn` is LUS4018. A load reads some write its thread has not seen past,
and gives `Wrote(id, r, got)`, not the state; where `got` is `.Final`, `r` is
the last write (`wrote_last`).

**The instructions.** Each takes the `Cell`, a part of the `Seen`, `saw:
In(before)` and the `Mask`, and gives `now`, above `before`, with `In(now)`
and the part of the `Seen` under `now`. Three formers say what it gives by
its order:

```
public Did = function (order: MemoryOrder, released: View, thread: ThreadId) -> ghost Type {
    match Writes(order) { .No { Releases(released, thread) } .Yes { Unit } }
};

public Carries = function (order: MemoryOrder, released: View, now: View, wrote: View) -> ghost Type {
    match Writes(order) { .No { ViewLessOrEqual(released, wrote) } .Yes { ViewLessOrEqual(now, wrote) } }
};

public Acquired = function (order: MemoryOrder, seen: View, now: View, thread: ThreadId) -> ghost Type {
    match Reads(order) { .No { Acquires(seen, thread) } .Yes { ViewLessOrEqual(seen, now) } }
};
```

A write with no `.Release` owes `Did`, what its thread released; its view
`Carries` what its thread had seen with `.Release`, and what it released
without. A read leaves its thread `Acquired`: having seen the view of the
write it read with `.Acquire`, and going to see it once it acquires
without.

```
public external load: function (
    at: Pointer(u64), order: constant MemoryOrder,
    id: Name = _, rule: function (value: u64) -> Phase = _, value: ghost u64 = _, w: Write = _,
    part: Part = _, thread: ThreadId = _, bound: Bound = _, before: View = _,
    cell: Cell(at, id, rule, value, w) = _, seen: Seen(at, id, part) = _, saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (got: u64, r: Write, now: View,
      cell, seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      wrote: Wrote(id, r, got),
      read: Acquired(order, view(r), now, thread),
      mask);

public external store: function (
    at: Pointer(u64), value: u64, order: constant MemoryOrder,
    id: Name = _, rule: function (value: u64) -> Phase = _, old: ghost u64 = _, w: Write = _,
    part: Part = _, thread: ThreadId = _, bound: Bound = _, before: View = _, released: View,
    cell: Cell(at, id, rule, old, w) = _, seen: Seen(at, id, part) = _, turn: Turn(at, id, w) = _, saw: In(before) = _,
    did: Did(order, released, thread) = _,
    mask: Mask(thread, bound) = _,
) -> (next: Write, now: View,
      cell: Cell(at, id, rule, value, next), seen: At(Seen(at, id, part), now), saw: In(now),
      turn: At(TurnOf(at, id, rule, value, next), now),
      wrote: Wrote(id, next, value), after: ViewLessOrEqual(before, now), behind: ViewLessOrEqual(view(next), now),
      carries: Carries(order, released, now, view(next)),
      mask);

public Exchanged = function (
    at: Pointer(u64),
    id: Name,
    rule: function (value: u64) -> Phase,
    value: u64,
    w: Write,
    expected: u64 = _,
    desired: u64,
    success: MemoryOrder,
    failure: MemoryOrder,
    thread: ThreadId,
    released: View,
    now: View,
    found: u64 = _,
    ok: Decision(found == expected),
) -> Type {
    match ok {
        .Yes {
            (
                same: value == expected,
                next: Write,
                cell: Cell(at, id, rule, desired, next),
                above: ViewLessOrEqual(view(w), view(next)),
                wrote: Wrote(id, next, desired),
                turn: At(TurnOf(at, id, rule, desired, next), now),
                carries: Carries(success, released, now, view(next)),
                read: Acquired(success, view(next), now, thread),
            )
        }
        .No {
            (
                r: Write,
                cell: Cell(at, id, rule, value, w),
                wrote: Wrote(id, r, found),
                read: Acquired(failure, view(r), now, thread),
            )
        }
    }
};

public external compare_exchange: function (
    at: Pointer(u64),
    expected: u64,
    desired: u64,
    success: constant MemoryOrder,
    failure: constant MemoryOrder,
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    released: View = _,
    open: rule(expected) == .Open = _,
    cell: Cell(at, id, rule, value, w) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    did: Did(success, released, thread) = _,
    mask: Mask(thread, bound) = _,
) -> (
    found: u64,
    ok: Decision(found == expected),
    now: View,
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    outcome: tracked Exchanged(
        at,
        id,
        rule,
        value,
        w,
        desired,
        success,
        failure,
        thread,
        released,
        now,
        ok,
    ),
    mask,
);

public ReadModifyWrite = ghost type { public Sum, public Difference, public Or, public And };
public read_modify_write_value = function (operation: ReadModifyWrite, value: Natural, by: Natural) -> Natural {
    match operation {
        .Sum { value + by }
        .Difference { truncated_difference(value, by) }
        .Or { bitwise(.Or, 64, value, by) }
        .And { bitwise(.And, 64, value, by) }
    }
};
public ReadModifyWriteFits = function (operation: ReadModifyWrite, value: Natural, by: Natural) -> ghost Type {
    match operation { .Sum { value + by < power_of_two(64) } .Difference { by <= value } .Or { Unit } .And { Unit } }
};
public external read_modify_write: function (
    at: Pointer(u64),
    by: u64,
    operation: constant ReadModifyWrite,
    order: constant MemoryOrder,
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    released: View,
    open: rule(value) == .Open,
    count_rule_is_never_held: function (any: u64) -> rule(any) != .Held = _,
    fits: ReadModifyWriteFits(operation, value, by) = _,
    cell: Cell(at, id, rule, value, w) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    did: Did(order, released, thread),
    mask: Mask(thread, bound) = _,
) -> (
    old: u64,
    same: old == value,
    new: ghost u64,
    updated: new == read_modify_write_value(operation, value, by),
    next: Write,
    now: View,
    cell: Cell(at, id, rule, new, next),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    above: ViewLessOrEqual(view(w), view(next)),
    wrote: Wrote(id, next, new),
    turn: At(TurnOf(at, id, rule, new, next), now),
    carries: Carries(order, released, now, view(next)),
    read: Acquired(order, view(next), now, thread),
    mask,
);
```

- `compare_exchange` expects an `.Open` value. `outcome` is a `match` on
  `ok`, so it is `tracked`; a `match` on `ok` that runs stands after the
  invariant is closed (section 4.8).
- `read_modify_write` reads the state, since its rule has no `.Held` value,
  `count_rule_is_never_held`, which the checker decides by a split on the
  rule (section 3.2); under a rule with a `.Held` value the call is LUS3002.
  It owes `fits`, as `+` and `-` do (section 2.12).
- The write of a compare and exchange or a read-modify-write is above the
  write it read, `above`, at every order; a store reads nothing.

**What an order moves.** A write publishes what stands under its view: `At(P,
view(next))` is `P` for a thread that has seen it. With `.Release` a thread
publishes what it holds, by `at_introduction` and `at_mono`; without, only
what a `fence(.Release)` released. A read with `.Acquire` takes it out by
`in_mono` and `at_elimination`; without, it becomes a `Pending` that
`fence(.Acquire)` takes. What is objective needs no order (`at_plain`,
`at_objective`). A compare and exchange or a read-modify-write moves what
the old state guarded to the new write by `at_mono`; a store leaves it under
its old stamp, for the holder of the `Turn`. So a token that is not
objective goes to another thread only through `spawn` and `join`, or by a
write with `.Release` and a read with `.Acquire`.

A shared cell is in the content of an `.Atomic` invariant, with what its
state guards under the view of its write:

```
(value: ghost u64, w: Write, cell: Cell(at, id, rule, value, w), held: At(R(value), view(w)))
```

A write goes from `R(old)` to `R(new)` by `at_step`, under the view of the
new write.

**A sequential cell.** A sequential cell is an atomic cell whose every access
is at `.Sequential`, so each access reads its last write and writes after
it: it has one state and no rule.

```
public external SequentialCell: function (at: Pointer(u64), id: Name, value: u64) -> tracked Type;

public external sequential_share: tracked function (at: Pointer(u64), value: ghost u64 = _, access: Access(at, value) = _)
    -> (id: Name, cell: SequentialCell(at, id, value), seen: Seen(at, id, 1));

public external sequential_unshare: tracked function (at: Pointer(u64), id: Name = _, value: ghost u64 = _,
                                          cell: SequentialCell(at, id, value) = _, seen: Seen(at, id, 1) = _)
    -> (access: Access(at, value));

public external sequential_load: function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: SequentialCell(at, id, value) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    got: u64,
    same: got == value,
    now: View,
    cell,
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    mask,
);

public external sequential_store: function (
    at: Pointer(u64), value: u64,
    id: Name = _, old: ghost u64 = _, part: Part = _, thread: ThreadId = _, bound: Bound = _, before: View = _,
    cell: SequentialCell(at, id, old) = _, seen: Seen(at, id, part) = _, saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (now: View,
      cell: SequentialCell(at, id, value), seen: At(Seen(at, id, part), now), saw: In(now),
      after: ViewLessOrEqual(before, now),
      mask);

public swapped = function (
    value: u64,
    expected: ghost u64 = _,
    desired: u64,
    found: ghost u64 = _,
    ok: Decision(found == expected),
) -> u64 {
    match ok {
        .Yes { desired }
        .No { value }
    }
};

public external sequential_compare_exchange: function (
    at: Pointer(u64),
    expected: u64,
    desired: u64,
    id: Name = _,
    value: ghost u64 = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: SequentialCell(at, id, value) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    found: u64,
    ok: Decision(found == expected),
    same: found == value,
    now: View,
    cell: SequentialCell(at, id, swapped(value, desired, ok)),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    mask,
);

public external sequential_read_modify_write: function (
    at: Pointer(u64),
    by: u64,
    operation: constant ReadModifyWrite,
    id: Name = _,
    value: ghost u64 = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    fits: ReadModifyWriteFits(operation, value, by) = _,
    cell: SequentialCell(at, id, value) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    old: u64,
    same: old == value,
    new: ghost u64,
    updated: new == read_modify_write_value(operation, value, by),
    now: View,
    cell: SequentialCell(at, id, new),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    mask,
);
```

- A `SequentialCell` is objective, has no part, and reaches no `Mask`. Its
  `Seen` is that of an atomic cell. No instruction that takes an order takes
  one, and no `Cell` is made from one or into one.
- Each instruction is the one of the target at `seq_cst` (section 5), and
  gives the state. A store needs no `Turn`.
- They publish nothing: no view of a write, no `Acquires`, no `Releases`.
  What a sequential cell guards is objective or under a stamp the thread
  takes out with an `In` it got elsewhere.

**A rising cell.** A rising cell is an atomic cell with one writer, whose
every write is a store that releases a value above the last. Its writes are
in the order of their values and of their views, so a reader that read
`got` has seen the view of every write of a value up to `got`.

```
public external RiseCell: function (at: Pointer(u64), id: Name, value: u64, w: Write) -> tracked Type;

public external rise_share: tracked function (
    at: Pointer(u64), value: ghost u64 = _, P: tracked Type, access: Access(at, value) = _, publish: P = _,
) -> (id: Name, w: Write, cell: RiseCell(at, id, value, w), seen: Seen(at, id, 1),
      saw: In(view(w)), publishing_appends_message_to_chain: At(P, view(w)), wrote: Wrote(id, w, value), turn: Turn(at, id, w));

public external rise_unshare: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    cell: RiseCell(at, id, value, w) = _,
    seen: Seen(at, id, 1) = _,
    turn: Turn(at, id, w),
) -> (access: Access(at, value));

public external rise_whole_seen: tracked function (at: Pointer(u64), id: Name = _, value: ghost u64 = _, w: Write = _,
                                              cell: RiseCell(at, id, value, w), seen: Seen(at, id, 1))
    -> (cell, seen, saw: In(view(w)));

public external rise_turn_last: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    mine: ghost u64 = _,
    cell: RiseCell(at, id, value, w) = _,
    turn: Turn(at, id, r),
    wrote: Wrote(id, r, mine),
) -> (cell, turn, same: r == w, value: mine == value);

public external rise_below: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    got: ghost u64 = _,
    cell: RiseCell(at, id, value, w) = _,
    wrote: Wrote(id, r, got),
) -> (cell, below: natural(got) <= natural(value));

public external risen: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    r1: Write = _,
    v1: ghost u64 = _,
    r2: Write = _,
    v2: ghost u64 = _,
    cell: RiseCell(at, id, value, w) = _,
    first: Wrote(id, r1, v1),
    second: Wrote(id, r2, v2),
    less_or_equal: natural(v1) <= natural(v2) = _,
) -> (cell, less_or_equal: ViewLessOrEqual(view(r1), view(r2)));

public external rise_load: function (
    at: Pointer(u64),
    order: constant MemoryOrder,
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: RiseCell(at, id, value, w) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    got: u64,
    r: Write,
    now: View,
    cell,
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    wrote: Wrote(id, r, got),
    below: natural(got) <= natural(value),
    read: Acquired(order, view(r), now, thread),
    mask,
);

public external rise_store: function (
    at: Pointer(u64),
    value: u64,
    order: constant MemoryOrder,
    id: Name = _,
    old: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: RiseCell(at, id, old, w) = _,
    seen: Seen(at, id, part) = _,
    turn: Turn(at, id, w) = _,
    saw: In(before) = _,
    grows: natural(old) < natural(value) = _,
    knows: ViewLessOrEqual(view(w), before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    next: Write,
    now: View,
    cell: RiseCell(at, id, value, next),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    turn: At(Turn(at, id, next), now),
    wrote: Wrote(id, next, value),
    after: ViewLessOrEqual(before, now),
    carries: ViewLessOrEqual(now, view(next)),
    behind: ViewLessOrEqual(view(next), now),
    mask,
);
```

- A `RiseCell` is objective; its `Seen`, `Turn` and `Wrote` are those of an
  atomic cell. `rise_share` gives the `Turn` to the one writer.
- `rise_store` takes `.Release` or `.Sequential` (LUS4026 otherwise), and
  asks the `Turn`, a value above the state, and that the writer has seen the
  last write.
- `risen` is the law: of two writes, the one of the lower or equal value has
  the lower or equal view. `rise_below` says that every write wrote at most
  the state.
- No other instruction takes a `RiseCell`, and no `Cell` is made from one or
  into one, so the law holds of every write.

What a rising cell publishes is held under the stamp of the write that
published it, with its `Wrote`, and `risen` brings the `In` of the write a
reader read to it. A read whose order does not acquire never passes a later
store (section 5).
## 5. Compilation

What runs is what is of class `free` or `linear` at the instance. Every
binder held at `ghost` or `tracked` is erased, and so is every erased
definition, every tracked function and every token: none is code, and none
is in a frame, a prototype or a symbol. A call of a total definition whose
result has no size and whose body reaches no `external` is no code, and
neither is building or taking apart a value of no size (section 3.3). A
function whose result is `constant` runs in the checker, and what runs
receives its value (section 2.15).

**Layout.** `size(T)` and `layout(T)` are the layout these rules give `T`
(section 2.10).

- A record is its fields in the program, in the order they are declared,
  laid out as a C struct of the target: each field at the next offset its
  alignment divides, and the size rounded up to the largest alignment. A
  tuple is the same. With no field in the program, the size is 0 and the
  alignment 1. A field of no size takes no byte and keeps its alignment.
- A field held at `ghost` or `tracked` has no byte, and so has a field whose
  type is of class `ghost` or `tracked` under the parameters of its type as
  they are declared. A type of no constructor has no byte.
- The types of the backend's table:
  - `FixedInteger(sign, width)` is its width in bits, aligned to its size.
  - `Float(precision)` is the unsigned integer of its width, its bits lowest
    first.
  - `Vector(sign, width, lanes)` is `count(lanes)` times the bytes of the
    width, aligned to the lesser of that size and 16, lane 0 lowest. Where
    the width or the count is not a constructor, `layout` of it is stuck.
  - `Byte` is one byte, at alignment 1.
  - `Pointer(T)`, `Thread(R)` and a function value are one word, aligned to
    the word, whatever their types name.
  - `Array(T, n)` is `n` times `T`, aligned as `T`.
  - `Unaligned(T)` is `T` at alignment 1.
  - `Text` has no size of its own. No other declared type of class `free` or
    `linear` has a layout (LUS6009).
- A type of one constructor is its record, with no tag.
- A type of several constructors in which every constructor but one has a
  field of a type of no constructor is laid out as that one alone. The others
  are never built, and a branch that takes one is unreachable code. Only the
  declared constructors of the head of the field's type are read, never its
  indices.
- A type of several constructors whose indices leave one constructor at
  each instance (section 3.3) has no tag: the record of each constructor is
  at offset 0, and the size is the largest of theirs, rounded up to the
  largest of their alignments.
- Any other type of several constructors has a tag. It has the niche shape
  where that applies and its definition does not say `#[tagged(W)]` (section
  2.2), and the tag shape otherwise.
- The tag shape has the tag at offset 0: the place of the constructor in the
  declaration, from 0, as an unsigned integer of the smallest of 1, 2, 4 and
  8 bytes that holds the last one, or of `W`. The record of each constructor
  starts at the first offset after the tag that the largest of their
  alignments divides. The alignment is the largest of the tag's and theirs,
  and the size is that start plus the largest record, rounded up.
- The niche of a scalar is the range `lo ..= hi`, which may wrap, of the
  values it can hold: of a `Pointer` or a `Thread`, `1 ..= 2^64 - 1`; of a
  tag, `0 ..= n - 1` for `n` constructors; of a field `f` of unsigned integer
  type in a constructor of a named `type`, the values left by every field of
  that constructor held at `ghost` whose declared type is
  `NaturalLess(natural(f), c)`, `NaturalLessOrEqual(natural(f), c)`,
  `NaturalLess(c, natural(f))` or `NaturalLessOrEqual(c, natural(f))`, `c` a
  numeral; of any other scalar, every value. A tuple takes no niche from its
  proofs. The niche of a layout is the niche of one scalar in it, at its
  offset: of a record, that of the field that leaves out the most values, the
  first of equals; of `Unaligned(T)`, that of `T`; of the tag shape, its tag;
  of the niche shape, its scalar with the values it takes. An array and a type
  with no tag have none.
- The niche shape applies where every constructor but one, `held`, takes no
  byte, and the niche of `held` leaves out at least as many values as there
  are other constructors. It is the record of `held`, aligned to the largest
  alignment among the records. With `k` others, the `j`-th other in the
  declaration, from 0, is the value `lo - k + j` of the scalar, modulo
  `2^(8 width)`; every other value is `held`; and the scalar then holds
  `lo - k ..= hi`. So `Option(Pointer(T))` is one word, `.None` the zero;
  and where the tag of `Error` holds `0 ..= 20`, `type { Failed(error:
  Error), Cancelled, TimedOut }` puts `.Cancelled` at 254 and `.TimedOut` at
  255.
- A some-type is laid out as the tuple of its fields, the parameters left out
  erased (section 2.13).

The type of every binder of class `linear` or `free` has a layout once the
`Type` arguments and the keys are known, and it is LUS6002 where it has none:
a type stuck on an erased value; a field whose type mentions a `Type` the
same constructor or tuple binds; an `Array(T, n)` held by value whose `n` is
not closed; a type that holds itself, or a type of its cycle of forward
declarations, at the same or a larger type, in a field not behind a
`Pointer`; and a type of `2^64` bytes or more. Such a type is refused wherever
the build lays it out, behind a `Pointer` too.

**Instances.** Every `Type` binder, every key (section 2.15) and every binder
whose type is a function type to `Type` is monomorphized, from `main`
outwards. A generic definition is compiled once per instance, and a binder
whose type is of class `ghost` or `tracked` at the instance is erased there.
Two instances that differ only in a variable of the program are one. A call
whose type arguments erase a binder that the body of the callee reads, by
handing it to an `external` at a binder in the program or by matching on it
with more than one branch, is LUS6008. Every instance is reached from `main`
in finitely many steps (section 2.15, LUS6004).

`main` is the C `main` of the program: it receives nothing and returns 0. A
`main` that gives an `Exited` never returns, since `exit` ended the process
(section 4.2).

**Control.**

- A `match` reads the tag, or the scalar of the niche, and jumps; it reads no
  field. A `match` on a key, on a top-level definition whose value is a
  constructor, such as `target` (section 6), or on a value that is not in the
  program (rule 5 of 1.3) is its branch, and reads nothing at runtime. The
  body of a row reached on two paths is one block (section 2.6).
- A call in tail position to the enclosing definition, or to one of its
  cycle of forward declarations, is a jump, so such calls run in constant
  stack. A recursive call anywhere else uses the stack in a `function` and is
  LUS5002 in a `loop`.
- A `loop` is compiled in place: its state is in registers, and `self`, or a
  call of its label, jumps to the top.

**Values.**

- A `free` value is copied bit by bit, and a `linear` one is moved. There is
  no reference counting and no garbage collector.
- A read is one load for each leaf of its type, and a write one store for
  each. A field step is a constant offset, and `index` and `slice` are an
  addition. A write of a variant stores its tag and the leaves of its
  constructor, and no other byte.
- A local is a register, or, when it has an address, a slot of the frame
  from its binding to its `}` (section 2.10). `alloca` is a variable-length
  array, whose cell ends at the `}` of its block, and in a loop at the end of
  each turn (section 4.2).
- A parameter in the program that the result names, a bare name after `->`,
  is given back in place: nothing is copied. `f(x)` copies a `free` value of
  any size, and `f(at = x.pointer)` passes one word. A call through a
  function value, and a call from C, pass such a binder as its leaves and get
  it back as its leaves.
- An array, a record or a variant of more than 4096 leaves, a variant with
  no tag, and a variant one of whose constructors holds such an array are
  held in memory and passed by their address. A function gives one back into
  a slot its caller passes, as C's `sret`. One block is copied into another
  only where one of the two is written while the other is still read.
- `[e; n]` is `n` stores of `e`, and `[.Uninitialized; n]` is nothing.
- A function value is a code address. A lambda is a closed top-level
  function, with no captures and nothing allocated (section 2.5). A call
  through a function value is indirect, but a call of a field of an instance
  given as a key is a direct call (sections 2.15 and 4.7).
- A mention of a top-level definition that is not a function is its value
  form, never a call (section 2.15). A constant and a string literal are in
  read-only static data, once. A cell of static memory and a declared value
  are data symbols (section 2.2). A field path on a module is the field.

**Symbols.** The root module is the file named on the command line of `lus
build` or `lus run`, the one that holds `main`. Each `public` definition of
it that runs is a symbol whose C prototype is read as that of a declared
function is (below), but one with a `Type` binder or a key, or that takes or
gives an array by value or a code address, is no symbol. A `public` constant
is no symbol. A `public` definition whose value names a function of the
program is an alias of its symbol, and one whose value names a declared
function is the C symbol itself.

**Atomics.** An instruction of `atomic.lus` is one atomic instruction of the
target, at its order of C11: `.Relaxed`, `.Acquire`, `.Release`,
`.AcquireRelease` for `acq_rel` and `.Sequential` for `seq_cst` (section
4.10). An instruction over a sequential cell is at `seq_cst`. An atomic cell
has the layout of the cell it was made from, and a `SequentialCell` has no
bytes. A read whose order does not acquire never passes a later store: on
Arm, POWER and RISC-V a branch on the value read follows it. On arm64 an
instruction that writes a sequential cell is followed by `dmb ish`, and one
that reads it is preceded by `dmb ishld`.

**Declared functions.** A declared function that runs is an instruction
where the backend's table has it, and a C symbol otherwise.

An instruction is lowered in place at its instance, with no call. The table
holds the operations of `fixed_integers.lus`, `floats.lus`, `simd.lus`,
`memory.lus`, `bytes.lus`, `atomic.lus` and `device.lus`, and
`prophecy.resolve`, which is nothing. `retype`, `bytes_of`, `value_at`,
`bytes.pack` and `bytes.unpack` are no instruction. `device.read` and
`device.write` are volatile (section 4.2). An operation on floats has no
flag: none reads or changes the floating-point environment, nothing is
fused or reordered, and a fused multiply-add is only where the program names
one. Some instructions call C:

- `allocate` and `allocate_array` call `malloc`, size 0 too, and a null is
  `.None`; `resize_array` calls `realloc`, and on failure the block stays
  where it was; `deallocate`, `deallocate_array` and `deallocate_libc` call
  `free`; `move_array` calls `memmove` and `copy_bytes` `memcpy`;
- `puts` and `exit` call the C functions of those names;
- `spawn` and `join` call `pthread_create` and `pthread_join`, with one block
  from `malloc` for each thread, which `join` frees. Where `malloc` or
  `pthread_create` fails, `spawn` gives the state back (section 4.2).

A C symbol is called with the C convention of the target. Its C prototype
has its binders in the program that have a size, in order, and its C result
is the fields in the program of its result; tokens and erased binders are
absent. An unsigned integer of `N` bits is `uintN_t`, a signed one `intN_t`,
a `Byte` `unsigned char`, an `f32` `float` and an `f64` `double`, a
`Pointer(T)` `T *` and a `Pointer(Text)` `char *`; an `Unaligned(T)` is `T`,
and a record with such a field the packed C struct; a tuple or a variant is
the C struct of its layout, and a value held in memory inside it crosses as
its bytes. An array (LUS6010), a code address (LUS6011) and a vector
(LUS6015) do not cross by value. The symbol is the name written after `=` in
the declaration, or else the name of the `external`, and it has one C type
(LUS6006). A declared function is called, and never used as a function
value (LUS6014).

A declaration written with `...` is a C function that takes more arguments
than it names. Its C type is what stands before `...`, followed by `...`,
and each call passes after them the binders written after `...`, where the
target passes the arguments of `...`. Several declarations may name one
symbol, `= "open"`, where they agree on what stands before `...` and on the
result (LUS6006). A binder after `...` that C would promote, an integer
narrower than 32 bits, a `Byte`, a variant or an `f32`, is LUS6013.

No C header is read: each C function and type a program uses is declared by
an `external`. The linker finds a symbol in the C library of the target, or
in what `lus build` and `lus run` are given: a library by `-l NAME` in the
directories `-L DIR` adds, and C files, objects and static libraries by their
paths, in that order.

The compiler tells LLVM what the checker proved of the accesses of a
`Pointer` parameter, as `noalias`, `readonly`, `dereferenceable` and
`nonnull`. None changes what a program means, and `lus build
--no-attributes` drops them; the attributes of section 2.2 stay.

## 6. System library

The library is in `library/`, under the root `std`. The names the checker knows
(section 2.11) and the instructions of the backend's table (section 5) are
definitions of its files under the root `std`. A file of a program with the
same name, `app.memory`, is not the library, and its `external`s are C
symbols. `std.prelude` and `std.fixed_integers` are in scope in every file.

**The target.** A run checks and builds for one target, `arm64-apple` or
`x86_64-linux`, given by `--target` to `lus check` and `lus build`, and this
machine otherwise; `lus run` builds for this machine. The compiler writes the
module `std.target` for it, and a `target.lus` under `std` is not read:

```lus
public Target = free type { public Arm64Apple, public X86_64Linux };

public target: Target = .Arm64Apple;   // or .X86_64Linux
```

What differs between targets is a `match` on `target`, of which only the
branch of the target is code (section 5). A type that differs is a function
of a `Target`, and a body that builds a value of it matches on `target` with
that function at `target` as the expected type, so each branch is checked at
the type of its own machine (section 2.6).

**Files.** Each file states its definitions. The language rests on these:

| File | Section |
|---|---|
| `prelude.lus` | 1.3, 2.10, 3.4, 4.6, 4.7 |
| `fixed_integers.lus`, `floats.lus`, `rounding.lus` | 2.11 |
| `simd.lus`, `memory.lus`, `bytes.lus` | 2.10, 3.5, 4.6 |
| `effects.lus`, `system.lus`, `threads.lus`, `device.lus` | 4.2 |
| `orders.lus`, `decidable_orders.lus`, `stream.lus` | 4.7 |
| `invariant.lus` | 4.8 |
| `logical.lus`, `prophecy.lus`, `trade.lus` | 4.9 |
| `atomic.lus` | 4.10 |
| `classical.lus`, which no other file of the library imports | 3.9 |

The other files of the library are programs over these.

## 7. References

Theory the core follows:

- Atkey, *The Syntax and Semantics of Quantitative Type Theory*, LICS 2018.
- McBride, *I Got Plenty o' Nuttin'*, 2016. The classes `{0, 1, w}`.
- Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021.
- Theocharis and Brady, *Type Theory With Erasure*, 2026. Erasure and
  non-interference; rule 5 of section 1.3 is outside it.
- Letouzey, *Extraction in Coq: An Overview*, CiE 2008. Rule 5 of section 1.3.
- Krishnaswami, Pradic and Benton, *Integrating Linear and Dependent Types*,
  POPL 2015. Rule 6 of section 1.3.
- Diaconescu, *Axiom of Choice and Complementation*, Proceedings of the AMS,
  1975. Section 3.9.
- Nelson and Oppen, *Fast Decision Procedures Based on Congruence Closure*,
  JACM 1980, and Nieuwenhuis and Oliveras, *Proof-Producing Congruence
  Closure*, RTA 2005. Section 3.2.
- Pugh, *The Omega Test*, CACM 1992, and Besson, *Fast Reflexive Arithmetic
  Tactics: the Linear Case and Beyond*, TYPES 2006. Section 3.1.

Systems the tokens come from:

- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost
  Types*, OOPSLA 2023. `tracked`, and `Access` (sections 1.1 and 2.10).
- Xi, ATS. Views, and arrays as iterated separating conjunction.
- Boyland, *Checking Interference with Fractional Permissions*, SAS 2003.
  Parts of an access (section 2.10).
- Pulte et al., *CN: Verifying Systems C Code with Separation-Logic
  Refinement Types*, POPL 2023; Fromherz et al., *Steel: Proof-Oriented
  Programming in a Dependently Typed Concurrent Separation Logic*, ICFP 2021;
  Jacobs et al., *VeriFast: A Powerful, Sound, Predictable, Fast Verifier for
  C and Java*, NFM 2011. The search for tokens (section 4.6) and the frame of
  a loop (section 2.14).
- Müller, Schwerhoff and Summers, *Viper: A Verification Infrastructure for
  Permission-Based Reasoning*, VMCAI 2016. Sections 2.14 and 4.9.
- Pottier and Protzenko, *Programming with Permissions in Mezzo*, ICFP 2013.
  Section 2.5.
- Jung et al., *Iris from the Ground Up: A Modular Foundation for
  Higher-Order Concurrent Separation Logic*, JFP 2018. Sections 4.6, 4.8 and
  4.9.
- Dang, Jourdan, Kaiser and Dreyer, *RustBelt Meets Relaxed Memory*, POPL
  2020; gpfsl; Compass. Section 4.10.
- PulseCore and VerusBelt. Sections 3.6 and 4.8.
- Protzenko et al., *Verified Low-Level Programming Embedded in F\**, ICFP
  2017. Erasure at extraction.
- Davies and Pfenning, *A Modal Analysis of Staged Computation*, JACM 2001,
  and Kovács, *Staged Compilation with Two-Level Type Theory*, ICFP 2022.
  Section 2.15.
- Austral and Clean. Tokens with no garbage collector.

## 8. Errors

Every error has a code that never changes. The first digit is the phase: 0
syntax, 1 names and modules, 2 types, 3 holes, 4 usage, 5 recursion, 6
layout, 7 the kernel. A code that starts with 9 is a limit or a fault of the
compiler, and says nothing about the program. An error names what the
section of its rule says it shows, and a failed hole also says what asked
for it: a `_` the program wrote, an operator, the measure of a loop, or a
cast of section 3.4.

**Grounds.** A rule refuses a program only for the soundness of what the
checker guarantees, for what is read to be what runs at no hidden cost, or
so that checking ends. Two spellings of one thing are both accepted, and
nothing is said of either: there are no warnings.

**Terms.** An error writes a term so that it resolves where the error
stands: a name the file binds from another module bare, a name of a module
the file binds behind that name, `memory.Access`, and any other name behind
the module's whole path, `std.memory.Access` (section 2.9). It writes an
operator where one stands for the call (section 2.12), in `{ }` where what
stands around it would bind otherwise; `x` for `natural(x)` and
`integer(x)` where the place reads `x` so; and a literal of `Integer` as its
number. `lus dump core` writes every call by its name.

**What a run reports.** Every syntax error of every file. A file with a
syntax error is not checked further, and neither is a module that reaches it.
Each top-level definition gives at most one error. A definition that failed
keeps its declared type, so what mentions it is still checked, and a `type`
that failed after its parameters keeps the type they give, with no
constructor. What cannot be checked is listed: a definition as `not checked:
MODULE.NAME (mentions NAME)`, with the first name it mentions that has no
type, and a module that reaches a file with a syntax error, a module not
found or a module on a cycle as `not checked: NAME (imports NAME)`. Errors
come in the order of the modules, a module after the ones it reaches and
ties by path, and inside a module by position; the same source gives the
same bytes. The exit status is not zero when there is an error, and a run
with an error compiles nothing.

The text form writes `error[LUS2001]`. `lus check --format json` writes one
object on each line for each error, with `code`, `error`, `file`, `start`,
`end`, `message`, `data`, `notes` and `edits`, and an object `{"not_checked":
NAME, "because": NAME}` for what was not checked. `start` and `end` have
`line` and `column`, from 1, and `offset`, from 0, all in bytes. `data` holds
what the error names, a number that may pass `2^53` as a string. A note has
`file`, `start`, `end` and `message`.

**Fixes.** An edit has `file`, `start`, `end` and `replacement`: the bytes
from `start` to `end` give way to the replacement. The edits of one
error are applied together or not at all, and may stand in another file
of the run. `lus check --fix` applies them in rounds, writes only the files
of the paths the run names, and checks again after each round. A round that
brings an error with no edit that the round before did not have is taken
back, and the fixes stop.

**Limits.** The checker never overflows its stack. It stops at a depth of
10,000, and at 10,000,000 calls evaluated for one definition. The moves, the
builds and the splits of the search, and the equations of constructors that
3.2 takes apart, spend that same work of the definition. A definition that
passes a limit is LUS9002, and so is a hole or a search that passes a limit
of sections 2.14, 3.1, 3.2, 3.3, 3.6 or 4.6, and a definition the kernel
cannot finish within its own limits of depth and steps: no rule was broken,
so it is no LUS7001.

| Code | Error | Section |
|---|---|---|
| LUS0001 | syntax error | 2.1 |
| LUS0002 | a character that starts no token | 2.1 |
| LUS0003 | a string not closed on the line it starts on | 2.1 |
| LUS0004 | an unknown escape in a string | 2.1 |
| LUS0005 | a statement that is not allowed here | 2.1, 2.9 |
| LUS1002 | a path from a root reaches no file | 2.9 |
| LUS1003 | modules form a cycle | 2.9 |
| LUS1004 | unknown name | 2.9 |
| LUS1005 | a name is not `public` | 2.9 |
| LUS1006 | a forward declaration has no definition | 2.2 |
| LUS1007 | a name is defined twice, or bound twice by one pattern | 2.2, 2.6 |
| LUS1010 | a module or a root where a type or a value is asked | 2.9 |
| LUS1013 | a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder | 2.9 |
| LUS1014 | an unknown attribute | 2.2 |
| LUS1015 | an attribute that does not fit where it stands | 2.2 |
| LUS2001 | type mismatch | 1.5, 3.4 |
| LUS2002 | cannot infer | 2.3, 2.13 |
| LUS2003 | a branch for a constructor that unification omits | 2.6 |
| LUS2006 | universe levels form a cycle | 1.4, 4.8 |
| LUS2008 | wrong number of arguments | 2.3 |
| LUS2009 | no binder or field of that name | 2.3, 2.6 |
| LUS2010 | a value that is not a function is called | 2.3 |
| LUS2011 | a value has no such field | 2.9, 2.10, 2.13 |
| LUS2012 | a block has no value, and one is expected here | 2.7 |
| LUS2013 | a match on a value whose type has no constructors to look at | 2.6 |
| LUS2014 | a constructor has no branch | 2.6 |
| LUS2015 | an integer literal does not fit | 2.11 |
| LUS2016 | an operator cannot be used here | 2.12 |
| LUS2017 | a declaration writes bare `Type` | 2.2 |
| LUS2018 | a mark that does not fit or stands inside a larger type, or `constant` out of its place | 1.2, 2.4, 2.15 |
| LUS2019 | a class argument does not fit | 1.2, 1.3 |
| LUS2021 | a hole in a runtime position | 2.3 |
| LUS2022 | a default on a binder the call cannot leave out | 2.3 |
| LUS2023 | a tuple type where a value is expected | 2.13 |
| LUS2024 | an unknown constructor | 2.3 |
| LUS2025 | a constructor with nothing to give its type | 2.3 |
| LUS2027 | a block has a value, and none is expected here | 2.7 |
| LUS2029 | a `constant` is stuck | 2.15 |
| LUS2030 | a key or a constant given a term that is not closed | 2.15 |
| LUS2031 | a declared value that nothing can give | 2.2 |
| LUS2032 | a binding takes a name already in scope | 2.7 |
| LUS2034 | a write to a constant, or a call the checker runs, on a path that depends on the input | 2.15 |
| LUS2035 | a computed value that cannot reach runtime code | 2.15 |
| LUS2036 | a tuple value where a type is expected | 2.1, 2.13 |
| LUS2037 | a parameter and a field of a type share a name | 2.4 |
| LUS2038 | `.pointer` or an index on what is no place | 2.10 |
| LUS2039 | a part written with a zero | 2.11 |
| LUS2040 | a write to a top-level definition | 2.7 |
| LUS2041 | a call of `main`, `self` inside it, or its name as a value in code that runs | 4.2 |
| LUS2042 | a `match` on an `Exited` | 2.6, 4.2 |
| LUS2045 | data taken out of a proof | 1.3 |
| LUS2047 | a field of a proposition is not objective | 1.3 |
| LUS2051 | a lemma that states a rule is no rule of computation | 1.5 |
| LUS2055 | an entry is missing or given twice | 2.3 |
| LUS2056 | the names of an or-pattern or of a row reached on two paths do not agree | 2.6 |
| LUS3001 | an arithmetic hole fails | 3.1 |
| LUS3002 | an equality hole fails | 3.2 |
| LUS3003 | `NoSize` fails | 3.3 |
| LUS3005 | `Valid` or `Kept` fails | 3.5 |
| LUS3006 | the depth of a type is not below a level | 3.6 |
| LUS3007 | `Objective` fails | 3.8 |
| LUS3008 | an arithmetic hole is not decided | 3.1 |
| LUS4001 | usage of a binder does not match its class | 1.1, 4.2 |
| LUS4002 | an erased definition is used at runtime | 1.2 |
| LUS4003 | a runtime match on an erased value | 1.3 |
| LUS4004 | a lambda or a local function captures a runtime variable | 2.5 |
| LUS4005 | a read of a cell that is not full | 2.10 |
| LUS4006 | a cell that cannot die | 2.10, 4.2 |
| LUS4008 | two addresses neither the same nor apart | 4.6 |
| LUS4016 | a `mutable` writes a value of another layout | 2.10 |
| LUS4018 | there is no access here | 2.10, 4.6 |
| LUS4019 | an access is not whole | 2.10, 4.6 |
| LUS4020 | several tokens answer a request | 4.6 |
| LUS4021 | a call that takes or gives a value used once stands where nothing is counted | 1.3, 2.15 |
| LUS4022 | a value that holds tokens is opened outside its module | 4.6 |
| LUS4023 | tokens differ where paths meet | 2.6, 2.14, 4.6 |
| LUS4024 | more than one instruction while an atomic invariant is open | 4.8 |
| LUS4025 | a mask, an open invariant or a `Blocking` is stored | 4.8 |
| LUS4026 | an order that its instruction does not admit | 4.10 |
| LUS4028 | a lambda captures a fact that is not objective | 2.5 |
| LUS4029 | an instruction that a sequential invariant does not admit | 4.8 |
| LUS4030 | a write in an erased position to a local bound outside it | 2.7 |
| LUS5001 | recursion is not structural | 2.8 |
| LUS5002 | a call to a loop is not in tail position | 2.14 |
| LUS5003 | something that may not end is in an erased position | 2.8 |
| LUS5004 | a type mentions itself where it is not strictly positive | 2.4 |
| LUS5005 | cannot prove that it ends | 2.14 |
| LUS6002 | a runtime binder has no layout | 5 |
| LUS6004 | a definition of a cycle gives an instance binder an argument that grows from a binder it reaches again | 2.15 |
| LUS6005 | `main` has the wrong type, or the file has no `main` | 4.2 |
| LUS6006 | an `external` symbol has two C types | 5 |
| LUS6008 | an instance erases a binder the generic body reads | 5 |
| LUS6009 | a declared type in the program that the backend does not know | 2.2 |
| LUS6010 | an array crosses to C by value | 5 |
| LUS6011 | a code address crosses to C | 5 |
| LUS6013 | a C function with `...` is given what C promotes there | 5 |
| LUS6014 | a declared C function is used as a function value | 5 |
| LUS6015 | a vector crosses to C | 5 |
| LUS7001 | the kernel refuses a definition the checker accepted, a defect of the compiler | 0 |
| LUS9002 | a limit of the compiler | 8, 2.14, 3.1, 3.2, 3.3, 3.6, 4.6 |
| LUS9003 | an error inside the compiler | 2.10, 3.1 |
| LUS9005 | the evaluation of a `constant` was cut short | 2.15 |
