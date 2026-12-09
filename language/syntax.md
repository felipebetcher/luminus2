# Syntax

## Grammar

```
file    ::= stmt*
stmt    ::= [attrs] [public] name = expr ;               a definition (top level only)
          | [attrs] [public] name : expr = expr ;        a definition with a type (top level only)
          | [attrs] [public] name : expr ;               a forward declaration (top level only)
          | [attrs] [public] external name : expr [= string] ;  a declaration (top level only), with its C symbol
          | ( field, ... ) = expr ;                   names from a module (top level with public; a block without)
          | pattern = expr ;                          a binding (blocks only)
          | mutable name step* = expr ;                   a write (blocks only)
          | name : expr = expr ;                      a binding with a type (blocks only)
          | pattern = expr else { branch* } ;         a binding with exits (blocks only)
          | expr ;                                    a statement (blocks only)
attrs   ::= # [ attr, ... ]                           what is read of a definition (Definitions)
attr    ::= name [ ( arg, ... ) ]
block   ::= { stmt* [ expr ] }                        the last expression has no ;
expr    ::= prefix* operand | expr operation expr
prefix  ::= mark | constant                              in this order, each at most once
          | lowest mark                               before `Type` only
mark    ::= free | linear | ghost | tracked | proposition
operand ::= primary postfix*                          no postfix after a primary that ends in }
postfix ::= ( arg, ... ) | step | . pointer | . break
          | . ( arg, ... )                            the constructor with no name of the type on its left
step    ::= . name | . dereference | [ expr ]
primary ::= Type | self | Self | name | number | string | _ | . Ctor
          | . ( arg, ... )                            the constructor with no name of the type expected
          | ( binder, ... )                           a tuple type
          | ( arg, ... )                              a tuple value
          | [ expr, ... ] | [ expr ; expr ]           a list or an array value
          | block
          | [mark] type [name] [ ( binder, ... ) ] { ctors }
          | [mark] function [name] ( binder, ... ) [ -> result ] [ block ]
          | function ( field, ... ) block             a lambda
          | match expr { branch* }
          | loop name [ ( binder, ... ) ] [unbounded] block
result  ::= expr | ( given, ... )                     a tuple type, whatever its first entry
given   ::= binder | name [ = expr ]                  a name with no type gives a parameter back
binder  ::= name : expr [ = expr ]
arg     ::= expr | name = expr
field   ::= [public] pattern | [public] name = pattern
ctors   ::= ctor, ... | [public] ( binder, ... ) [ : expr ]    named constructors, or one with no name
ctor    ::= [public] Ctor [ ( binder, ... ) ] [ : expr ]
branch  ::= pattern block
pattern ::= . Ctor [ ( field, ... ) ] | . ( field, ... ) | ( field, ... ) | name | _
          | pattern | pattern                         an or-pattern
          | pattern as name
operation      ::= * | / | % | + | - | < | <= | > | >= | == | !=
```

`;` ends a statement and a definition, whatever its expression ends in; the
last expression of a block has none and is its value ([Blocks](#blocks)). `,`
separates the entries of a list, and one trailing `,` is allowed. `:`
introduces a type, and `=` a value or a pattern. The grammar leaves these to
rules:

- **`#[`** opens a list of attributes, before a definition, a forward
  declaration or an `external`, at the top level only.
- **Where a statement stands.** A statement the grammar allows at the top
  level only, standing in a block, and one it allows in blocks only,
  standing at the top level, is LUS0005, "a statement that is not allowed
  here": `public`, an attribute, an `external` or a forward declaration in a
  block, and a write, a statement `e;` or a binding by a constructor pattern
  at the top level. So is `public` before an entry of a pattern in a block,
  and an entry of a pattern on a module that is no name
  ([Modules and visibility](#modules-and-visibility)).
- **A mark** is a mark wherever it stands, before any operand, a `match` or a
  block included; what it may stand on is
  [Where marks are written](theory.md#where-marks-are-written). **Prefixes**
  bind tighter than an operator and looser than a postfix: `constant f(x) + y`
  is `{ constant f(x) } + y`. `constant` before a type is the type of its
  computed values, and before any other expression computes it
  ([Constants and keys](values.md#constants-and-keys)).
- **Parentheses.** After `(` the first entry decides, by its tokens: `name :`
  starts a tuple type, whose entries are all binders; anything else starts a
  tuple value or a pattern. Mixing the two is a syntax error. A value of one entry is
  `name = expr` or `(name)`, the field `name` given the variable of that name
  ([Tuple types](#tuple-types)); any other `(e)` is LUS0001, since `{ e }`
  groups. A pattern of one entry is `(name)` or `(name = pattern)`. `()` does
  not exist.
- **A result.** After `->` a parenthesized list is a tuple type that may hold
  bare names of parameters ([The result](#functions)), one entry at least:
  `-> ()` is LUS0001, and a result of no value is `-> Unit`, or no `->`
  ([A function with no value](#functions)). Nothing continues the list
  after it.
- **`name =`** at the start of an entry is a label; `==` is another token.
- **`.`** where an operand or a pattern is expected starts a constructor:
  `.Name`, or `.(` for the constructor with no name
  ([Inductive types](#inductive-types)). After an operand it is a field step,
  `.dereference` or `.pointer` ([Paths](memory.md#paths)), or, before a
  name or `(`, a constructor of the type on its left
  ([Application](#application)). `.pointer` is not a step of a write or of a
  pattern. `.break` stands only after the name of a loop, called
  ([`loop`](values.md#loop)). After anything else it names a field that does
  not exist, LUS2011, as `break` is the only field of a loop's name.
- **No postfix follows a primary that ends in `}`**: a block, a `match`, a
  `function` with a body or a `type` is bound before a step or a call follows
  it. A call may follow a call: `compose(f, g)(x)`.
- **`[`** starts a list `[a, b]` or an array `[e; n]` where an operand is
  expected ([Literals](values.md#literals)), and an index after one.
- **`function`.** After `function [name] (`, an entry `name :` starts a
  binder list; any other first entry starts a lambda. `)` then `{` is a
  lambda with no parameter where a function type is expected, and otherwise
  a function with no parameter and no value. `)` then anything but `->` or
  `{` is the type `function ()`. A lambda and a function type have no label.
- **`...`** may be one entry of the binder list of the function type that is
  the whole type of an `external`, not marked `ghost` or `tracked`. Anywhere
  else, and a second time in one list, it is LUS0001. What it declares is in
  [Declared functions](compilation.md#declared-functions).
- **A binding** `pattern = expr ;` is read by the first `=` at the depth of the
  block. A statement that starts with `mutable` is a write: a path, `=` and a
  value ([Blocks](#blocks)). A path is not a pattern. At the top level a tuple
  pattern is a pattern on a module
  ([Modules and visibility](#modules-and-visibility)), and a write is LUS0005.
- **A branch** is a pattern and a block, with nothing between branches.
- **Operators** bind in three levels, tightest first: `*` `/` `%`; `+` `-`; the
  six comparisons. The first two are left associative; comparisons do not
  chain. A prefix binds tighter than every operator, so a mark on a comparison
  is written on a block, `ghost { 0 < count }`.
  [Operators](values.md#operators) says what an operator is.
- **A part.** `3/4` is two numbers and `/`, grouped as any operator
  ([Parts and rationals](values.md#literals)).
- **`_`** is a hole in an expression ([Application](#application)), ignores a
  field in a pattern ([`match`](#match)), and is a binder or a result field
  with no name in a signature ([Application](#application)).
- **`as`** names the pattern on its left, in any pattern but the scrutinee.
- **`public`** stands before a whole entry of a field list, at the top level
  only.

**Tokens.** A source file is UTF-8, and ASCII outside comments and strings.
A byte that is no UTF-8 is a character that starts no token. White space only
separates tokens.

- The punctuation is `(` `)` `{` `}` `[` `]` `,` `:` `;` `.` `...` `=` `==`
  `->` `=>` `*` `/` `%` `+` `-` `<` `<=` `>` `>=` `!=` `|` `#`, the longest
  token winning. `=>` is always a syntax error. `|` stands only between the
  patterns of an or-pattern. A character that starts no token is LUS0002.
- A comment runs from `//` to the end of the line.
- A name is a letter or `_`, then letters, digits and `_`. Names are
  case-sensitive, and case means nothing else. `_` alone is the hole.
- The reserved words are `Type`, `type`, `function`, `match`, `as`, `else`,
  `loop`, `break`, `unbounded`, `public`, `external`, `self`, `Self`,
  `constant`, `free`, `linear`, `ghost`, `tracked`, `proposition`, `pointer`,
  `mutable` and `dereference`. None can be a name or a field. `lowest` is a
  word only before a mark, where no name can stand, and a name elsewhere. `pointer`,
  `dereference` and `break` stand after a dot only, and `mutable` at the head
  of a write only.
- A number is a literal of [Literals](values.md#literals): decimal,
  hexadecimal or a float. A `-` right before its digits where an operand
  starts is part of the literal; after an operand it is the difference, so
  `x -1` is `x - 1`. `-`, white space, then digits where an operand starts is
  a syntax error.
- A string is between `"` and `"` on one line, with the escapes `\n`, `\t`,
  `\\`, `\"`, `\0` and `\xHH`. A string not closed on the line it starts on
  is LUS0003, and any other escape LUS0004.

## Definitions

`name = expr;` binds a name, and is not recursive: inside it `self` names the
innermost `function`, `Self` the `type`, a label after the word an outer one,
and the name of a `loop` that loop ([Inductive types](#inductive-types),
[Functions](#functions), [`loop`](values.md#loop)). These are in scope in the
body only, not in the parameters, the result type or the invariants of a
loop.

For mutual recursion, a forward declaration `g: T;` precedes the definition
of `g` in the same file, and within its cycle `g` is read as the self name.
The statements between an instance or a role declared ahead and its
definition are one block with it ([A stretch](tokens.md#traits-and-instances)).
Two `type`s that name each other are written so, each declared by the type
of its former ([A declared type](#inductive-types)). The definition may
write its type, which must convert with `T` (LUS2001). A
forward declaration with no definition in its file is LUS1006, and a name
defined twice in one file is LUS1007. The name is `public` when the
declaration or the definition says so.

A top-level name is in scope from the statement after its definition, or its
forward declaration, to the end of the file, and may be mentioned any number
of times.

**Attributes.** `#[name, ...]` before a definition or a declaration says how
it is compiled, how the values of the type it defines are laid out, how far
it is checked, or what the language reads of it. The checker reads nothing of
an attribute of compilation. An attribute of layout fixes the layout of the
type ([Layout](compilation.md#layout)), and so may change which reads of memory
are accepted, and nothing else. Each attribute stands only where its entry
says:

- `inline(always)`, `inline(never)`, of compilation: every call of the
  function is inlined, or none is. Each stands before a definition of a
  `function` with a body that runs, and applies to the code of each instance
  ([Constants and keys](values.md#constants-and-keys)), not to the lambdas
  inside.
- `rarely_called`, of compilation: the function is called rarely, so its code
  is laid out apart and its calls taken to be unlikely. It stands where
  `inline` does, and before an `external` of a function that runs.
- `tag(W)`, of layout, `W` one of `u8`, `u16`, `u32` and `u64`: the type
  has the tag shape with a tag of `W`, where the niche shape would apply
  ([Layout](compilation.md#layout)). It stands before a `type` that needs a tag
  ([No size](proofs.md#no-size)) and is not `ghost` or `tracked`, and `W` must
  hold the number of the last constructor.
- `budget(n)`, of checking, `n` a number above zero: the checker may spend
  on the definition `n` times each budget of the run
  ([Limits](errors.md#limits)). It stands before any definition.
- `role(name)`: the definition or declaration plays the role `name`
  ([Roles](library.md#roles)). It stands before a definition or an `external` in a
  file under the root `std`.
- `operation_on_values`: the declared function is a machine operation on
  values. The backend lowers it in place, as one instruction or none, and it
  reads and writes no memory and calls nothing
  ([Declared functions](compilation.md#declared-functions)), so a call of it
  is a step that touches no memory and no token
  ([Invariants](concurrency.md#invariants)). It stands before an `external` of
  a function that runs, in a file under the root `std`, whose type takes and
  gives no value used once (rule 6 of [Rules](theory.md#rules)): a token or
  an access among its binders or in its result does not fit.
- `instance`: the definition or declaration is in the table of instances
  ([Traits and instances](tokens.md#traits-and-instances)). It stands before a
  definition or an `external` whose type is a trait or a judgment at a
  former, in the module of the one or of the other. Its type says that it is
  an instance; the attribute says that it is the one the table gives, since
  two values of one trait at one type are two instances a program may write.
- `unfolds_only_when_closed`: a call of the function is unfolded only where
  its arguments are closed, or where conversion compares it with another head
  ([Conversion and equality](theory.md#conversion-and-equality)). It stands
  before a definition of a `function`.
- `polarity(T = p, ...)`, each `p` one of `contained`, `positive`,
  `negative` and `unused`: how the values of the former hold each binder
  named, and so how the walk of a type reads it
  ([What a type is made of](theory.md#what-a-type-is-made-of)). It stands
  before an `external` that gives a sort, and names binders of type `Type`
  of it.
- `depth(binder)`: the former reaches the level its argument `binder` gives
  ([Depth](proofs.md#depth)). It stands before an `external` that gives a
  sort, and names a binder of it of the `Natural` or of the `Bound` of a
  `Mask`.
- `log(binder = monoid, ...)`: the index `binder` of the former is a log that
  grows by the operation of `monoid`, a value of `Monoid` at the type of the
  index ([Where paths meet](#where-paths-meet)). It stands before a former,
  an `external` that gives a sort or a `type`, and each value is checked by its
  type there, under the binders before the index, as the type of the index
  is: `log(items = list_monoid())` before `ArrayList(T, items)` is the monoid
  of lists of each `T`. A name that is no binder of the
  former, or one named twice, is LUS1015.

Each says what the type of the declaration cannot. What a type can say, the
language says by a type: a property of a declared former, as that its values
do not depend on a thread, is an instance of its judgment at the former
([What a type is made of](theory.md#what-a-type-is-made-of)), and the laws of
a log are fields of its monoid.

`rarely_called`, `operation_on_values`, `instance` and
`unfolds_only_when_closed` take no arguments.
A name that is no attribute is LUS1014. An attribute anywhere but where its
entry says, with other arguments, or written twice, is LUS1015.

An attribute before a forward declaration is one of the definition it
declares, and stands where that definition may have it: `#[instance]
order: Order(Natural);` puts the definition in the table from the
declaration on, and the statements up to the definition in one block with
it ([A stretch](tokens.md#traits-and-instances)). One
attribute written before both the declaration and the definition is written
twice.

**Declarations.** `external name: T;` declares a name with a type and no
body, which the checker assumes. `external name: T = "symbol";` names its C
symbol: the bytes the string stands for, at least one and none of them
zero (else LUS0001), since an object file ends a name at a zero byte and
holds any other, as `fstat$INODE64` on `arm64-apple`; without it the symbol is the name ([Declared functions](compilation.md#declared-functions)).

**Declared functions** have the kind their type gives
([Three kinds of function](theory.md#where-marks-are-written)).
[Declared functions](compilation.md#declared-functions) says how one that runs is called.

**Declared types.** A declared type or former writes its class in place of
`Type`: `external Byte: free Type`, `external Pointer: function (T: Type) ->
free Type`. A bare `Type` there is LUS2017, "declare the class". Its class is
read as any class is ([Classes](theory.md#classes)), and its layout is in
[Layout](compilation.md#layout).

**Declared values.** A declared value in the program is an address, a value
of the role `Pointer` ([Roles](library.md#roles)): `external UART0: Pointer(u64);`,
given by the linker; [`main`](library.md#main) says what gives the right to
use it. A declared value of class `free` of any other type is LUS2031, since
each mention would be a hidden load: what a symbol holds is declared by its
address and read through it. A declared value of class `ghost` is an erased
constant, assumed as every declaration is. A declared function whose result
is `Empty` states that its binders never hold together: an erased or tracked
one is how two tokens that exclude each other are stated, and is false where
they can; one that runs never returns, as Rust's `-> !`. A
mark before the type of a declaration says how its name holds the value, as
on a binder ([Where marks are written](theory.md#where-marks-are-written)),
and these rules read the class so held: `external page: ghost u64;` is an
erased constant.

**The top level.** Only terms stand at the top level. A definition of
class `free` there is computed by the checker as `constant` computes
([Constants and keys](values.md#constants-and-keys)), written `constant` or
not, with its type written ([Literals](values.md#literals)). So a call that is
no term stands nowhere in it (rule 6 of [Rules](theory.md#rules)). No
top-level name, defined or declared, holds a value of class `linear` or
`tracked` by its type as applied (LUS2031): a module hands out a resource
through a function. Of a name declared ahead it is said at the forward
declaration, which writes the type.

## Application

**The callee.** A callee is what a list of entries is applied to: a function
value, a constructor, a type former, a tuple type, or a `loop` at its entry
and at each call of its name. It is either:

- **erased**: an erased function
  ([Where marks are written](theory.md#where-marks-are-written)), including a
  field or a binder of an erased function type, a type former, or a constructor
  or tuple of a type of class `ghost`;
- **counted**: a function that runs, a tracked function, a constructor or
  tuple of a type not of class `ghost`, or a `loop`.

The class of a type is read at its declaration, `T: Type` counting as `linear`,
so the constructors of `Option` are counted callees at every `Option(T)`, and
those of the `ghost type` `List` erased ones. A module is neither: its fields
are named in any order ([Modules and visibility](#modules-and-visibility)).

**Written and implicit.** A binder is **implicit** if and only if its
declaration writes a default: `= _`, found by the checker at each call that
leaves it out, or `= e`, which the call then gets. Every other binder is
**written**.

**One order.** The entries of a call, a constructor, a tuple value and a
pattern stand in the order of the declaration, at every callee: an entry
for a binder declared later never stands before one for a binder declared
earlier, and a name never moves an entry. An entry is read by its place: the
entries fill the written binders in order, and an implicit binder is left
out or given by name, `name = e`, at its place among them. An entry that
stands before one declared earlier is LUS2058, whose fix puts the entries in
order.

**Read where it stands.** The parts of a statement are read in the order
written. A part that waits on an unknown is read once the unknown is fixed,
and parts that wait are read, once fixed, in the order written. A part is
read against its expected type as that type stands where the part is read,
and where that type is not known there, the part's own type fixes it. So a
value is packed where a some-type is expected, a word is read as a number
where a number is, a `T` is its `.Initialized` where a `Content(T)` is, and a
`_` is a request to the search where a token is, only where that type is
known as the part is read. A later part does not read an earlier one again.
With `same = ghost function (T: Type = _, a: T, b: T) -> Unit`, a value `x`
of `Counted(count = .Zero)` and `y` of the some-type `Counted`,
`same(a = x, b = y)` is LUS2001: `a` fixes `T` to the full type, and `y` is no
value of it. `same(a = y, b = x)` packs `x`.

**Names at a callee that runs.** At a counted callee each written binder is
given under its name: `name = e`, or the bare `name` where the value is a
variable of that name. An entry with no name there is LUS2059. Its fix
writes the name of the binder its place fills, `minimum(a = x, b = y)` for
`minimum(x, y)`, except where the entry is the bare name of another binder
of the callee: `read(access, at)` against `(at, access)` would read `at =
access`, and only the program knows what it meant, so that error has no
fix. At an erased callee a written binder is read by its place, and may be
given under its name too, in its place: `join(b, a)` is `join(a = b, b = a)`,
and `Less(b, a)` the order the other way.

A name moves the place on, never back. An entry after `name = e` fills the
next written binder after `name`, so a written binder that does not run may
be passed over by naming the one after it: with `twin: ghost function (T: Type, a:
T, b: T) -> T`, `twin(a = x, y)` is `twin(T = _, a = x, b = y)`. A name for a
binder an entry before already filled by its place is given twice: `twin(u64,
x, T = u64)` reads `u64` as `T`, and is LUS2055. `_` is an
entry as any other, so where the callee runs it stands under its name too,
`name = _`. A pattern that does not want a field leaves it out rather than
naming it `_`: `.Some` takes any `.Some`, and `.(second = s)` and `(second)`
take `second` alone ([Patterns](#match)).

A written binder that runs is never left out, and an entry given twice is
an error (LUS2055). A binder **runs** at a call where its argument stands in
a position that runs or is tracked and the value given there is in the
program: held `free` or `linear` there, by its mark, its type as the call
applies it and the value it is a part of
([Counting](theory.md#classes)). So whether it runs may be known only once
unification fixes its type, and a binder of a call that stands in an
erased position, a type or a binding written `ghost`, does not run. A
written binder that does not run may be left out, and is then found as a
`= _` one is. Entries run in the order written, which is
the order of the declaration. A
constructor or tuple of one entry may write `(name)`, which names the field
`name` ([Tuple types](#tuple-types)), and a constructor whose entries are all
left out may be written bare, `.Yes`, or `.()` where it has no name. A
function call keeps its parentheses: `open_heap()`.

An entry by name that names no binder of the callee is LUS2009. More entries
by position than there are binders for them, or fewer where none may be left
out, are LUS2008, at a call, a lambda, a tuple value, a `type` with parameters
and a pattern alike. A call of a value that is not a function is LUS2010.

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
nth(items, index, in_bounds)            // an erased callee: by place
ArrayList(items, A = mine)              // a former, erased: A is implicit, by name at its place
.Some(value = x)                        // a constructor of a type that runs: under its name
```

`array_list.get(index = mid, vector)` is LUS2058, and `minimum(x, y)` at a
function that runs LUS2059.

A call reads the roles of the type it goes through: a function given to a
field of another function type is called as that field declares.

**`_` at a call.** `_` in the place of a binder asks the checker for it at
this call, as `= _` would: `nth(items, index, _)`, `name = _`. In the place
of a token it is a request to the search
([The search for tokens](tokens.md#the-search-for-tokens)), and no hole.
Anywhere else it is a hole (below), a `_` whose type is a proposition
included, as the law of an instance.

**What is left out.** A token, a binder declared `tracked`, is found by the
search of [The search for tokens](tokens.md#the-search-for-tokens) alone. Any
other binder left out is found by unification with the arguments, the found
tokens and the expected type; then, by its type, by the decisions of
[Decided holes](proofs.md#decided-holes), by the table of instances
([Traits and instances](tokens.md#traits-and-instances)), by a fact in scope
where its type is a fact
([The search for tokens](tokens.md#the-search-for-tokens)), or by a hypothesis
in scope where it is a proposition of the call (below); then by its default.
A stage that cannot read its question yet, a type whose head is an unknown,
waits, and no stage after it answers before it. Where the statement ends,
each stage reads its question as it stands, in this order.
What is still open is LUS2002, "cannot infer `name`; write `name = ...`". A
binder that runs is never found: one left out is LUS2008, whatever fills it,
and so is one passed over by a name, and this comes before LUS2002. A token the call names for a `= _` binder is
checked in its place, and one at an address proved the same is cast along that
proof ([Equal types](proofs.md#equal-types),
[The search for tokens](tokens.md#the-search-for-tokens)). The checker writes
calls of its own, for an operator ([Operators](values.md#operators)) and for
what the search builds
([The search for tokens](tokens.md#the-search-for-tokens)), and finds what they
leave out the same way.

**A proposition left out.** A binder is a **proposition of its call** when it
is no key, its type is of class `ghost` and stated of values, and nothing
else in the signature mentions it. A type is stated of values when it is a
`type` or declared former with a parameter or index that is no type, a
`type` with no constructor, a function type to one of these, or a stuck
call of a former declared `-> proposition Type` that takes a value. A type
that takes no value, as `Natural` or `List(T)`, is data and never searched.
Left out and left open by unification, it is answered:

- where its type is a fact, by the search
  ([Facts](tokens.md#the-search-for-tokens)), which proves the same each
  argument the call fixes and takes the one fact that answers; where two
  that say different things answer, the call names one, since the choice
  fixes what the call leaves open, and leaving it out is the error of two
  facts that answer ([Facts](tokens.md#the-search-for-tokens));
- where its type is a goal form of [Decided arithmetic](proofs.md#decided-arithmetic) with no unknown, by that
  section;
- otherwise, by a **hypothesis in scope** whose type converts with it: an
  erased variable, a field of a record or tuple in scope at any depth, or a
  proof a statement left with no name ([Blocks](#blocks)). Any proof says the
  same, so the innermost is taken, and finding it uses nothing;
- where its type holds an unknown, at the end of its statement, after the
  tokens: the hypotheses that unify with it answer in order, the innermost
  first, and the one taken fixes the unknown. Where a later proposition of the
  same statement is then left with no answer, the next is tried. Every choice
  is a variable in scope, erased, so none changes what runs.

**Defaults.** A default `= e` or `= _` goes only on a binder that does not run,
a key ([Constants and keys](values.md#constants-and-keys)), or any binder of an
erased callee; on a binder that runs it is LUS2022, since it would be a hidden
argument. A token takes `= _` alone, and `= e` on a token is LUS2022 too.
`e` is checked once, at the declaration, against the binder's type under the binders before it (LUS2001 there), and
each call that leaves the binder out reads it at the arguments of the call:
`ArrayList` declares `A: Allocator = memory.malloc, instance: A.Instance =
A.home(.())`, and the default of `instance` is read at the `A` of the call. A
default is put in where nothing in the call's statement fixes the binder, once
the tokens and hypotheses of the statement are found, and a later statement
never changes what a call took: with `mk = function (n: Natural = 0) -> Is(n)`,
`w = mk();` has the type `Is(0)`. The binders of a statement that take their
default are all decided at that point, before any default goes in: a default
never fixes a binder that has a default of its own, so the defaults of a
statement have no order. What the statement left is then read with all of
them in: a `_` with no default may be fixed by them, and two defaults that do
not fit are LUS2001 at the call, where writing one of the two lets the
statement fix the other. The written type of a binding, and the
signature of a function written with its body, are each a statement of their
own that ends before the value or the body is read, as when the function is
declared ahead: what they leave out is found from them and from the type
expected of the function, and only a `_` no stage fills is left for what
follows, which reads it as **Unification** says: what the binding itself
decides for the rest of its block reads it where the binding ends. A
recursive call takes defaults as any call does
([Termination](#termination)). The same holds for constructor fields, tuple
fields, lambda binders and the invariants of a loop.

`= _` on a binder of a function whose result is no type, where no later binder
and no result mentions the binder, the binder is no key, and no stage of
**What is left out** can answer it from its type, is a warning (LUS2053): no
call can find it. Those stages answer a type of one value, a proposition, a
token, a fact, a goal or a judgment a hole decides ([Proofs](proofs.md#decided-holes)),
such as `full: Full(content) = _`, a trait the table fills, and a call or a
field of a variable. A type whose head is a variable is what each call makes it:
`owes: Owes(a, b) = _` in a trait has one value at one instance and is a fact
at another. The fix takes `= _` off.

**Keys.** A key, `name: constant T`, is written at a call as any binder is
([Constants and keys](values.md#constants-and-keys)).

**`_` in a signature.** In the type of a parameter, `_` in the place of an
argument of class `ghost` is a new binder with no name: `read: Access(vector,
held, part = _)` takes an access of any part. In the tuple type of a result
it is a field with no name, `-> (piece: Access(element, _))`. A result that
is no tuple has no field to add, so `-> Frozen(at, _)` is LUS2002.

**A written log where one is found.** A function value whose result writes
a log ([Where paths meet](#where-paths-meet)) as known entries added to the
index `t` it was given stands where its type is asked with the entries left
to find, `F(join(t, _))`, `join` the operation of its monoid: the checker
wraps it in a lambda, and the entries are found as at a meeting. The reverse
is LUS2001: the entries a body finds are no part of its type, so its
signature must write them to stand where they are asked.

**Some value of a type.** A `type` with value parameters left out is the type
of some value of it, a **some-type**: `ArrayList(T = u64)` is an `ArrayList`
of `u64` with any `items`, and a bare former where a type is expected leaves
out every value parameter it can. Only a `type` leaves parameters out, and
only value parameters, which a former erases whatever their class. A
parameter that is a type is written, so a former with one is no some-type by
its bare name. A parameter with a default takes it, and those it fixes are
found. Before the dot of a constructor a former is read otherwise (below).

A some-type is written only as a former with its parameters left out. It is
a tuple of the parameters left out, as erased fields in order, then the
value, and a tuple pattern takes it apart ([Tuple types](#tuple-types)). With
no parameter left out it is the type itself. A value of the full type is packed
where the some-type is expected, as that type stands where the value is read
(Read where it stands, above). A path, a pattern, a constructor or the cut of
an access goes through a some-type to its value, and a parameter left out is
reached by its name, `held.items` ([Inductive types](#inductive-types)). A
`Pointer` over a some-type points to the value only. Where an access to the
cell states `.Initialized(value)`, the address is also a `Pointer` of the full
type at the parameters `value` packs ([Views](memory.md#views)).

**Lambdas.** A lambda's parameter list is positional ([Functions](#functions)).
It lists the binders its type writes, and binds an implicit one by name when it
needs it, at its place, `function (y = pair, smaller) { ... }`; the others are in scope with
no name. So a lambda for a tracked function type whose binders are all implicit
is `function () { ... }`. A lambda given as an entry whose type names an
unknown of its statement, one a token found at the end of the statement
fixes included, waits for it, as any step waits on an unknown, and is
checked once it is fixed, so its patterns may take apart a type only a token
of the statement fixes.

**Constructors.** A constructor `.name` takes its type from where it stands,
the expected type or the matched type, with no look-through: `.None` where a
tuple type is expected is LUS2024, as is a misspelled constructor, whose
error lists the type's constructors. A some-type is the one tuple type a
constructor goes through. The parameters of its `type` come from that type:
`.Nil`. A constructor with no name ([Inductive types](#inductive-types)) is
`.(...)` and takes its type the same way; it keeps its parentheses where every
entry is left out, `.()`, as a call does. `(a, b)` is always a tuple and
`.(a, b)` always a constructor: `.(a, b)` where a tuple type is expected is
LUS2024, and a tuple where a record is expected is a mismatch (LUS2001).
`.Some` with no type around it is LUS2025, and so is `.(a, b)`. A bare name is
never a constructor, and a constructor is no function value:
`function (x) { .Some(value = x) }`.

**A constructor with its type.** Where nothing gives the type, it is written
before the dot: `Natural.Successor(k)`, `Point.(x = 0, y = 0)`. There stands a
`type`, or the former of one applied to the parameters the writer states, by
position or by name. Each parameter not stated is found as an argument a call
leaves out is: from the fields and the expected type, then by its default. One
that nothing fixes is LUS2002. So `List.Prepend(head, rest)` finds `T` from
`head`, and `Pair(u64, u64).(first = 1, second = 2)` states what the literals
do not fix. Nothing is packed there: a bare former before the dot is no
some-type (above), and leaves out a type parameter too, since the fields fix
it. What stands before the dot reduces to a `type` applied, with the
parameters not stated left open, or it is LUS2024: a type variable, or a former
whose `match` waits on a parameter, has no constructor to name. It is in scope,
and the constructor exported
([Modules and visibility](#modules-and-visibility)). In a pattern the matched
type gives the type, and only `.name` and `.(...)` stand.

**Unification.** It is higher-order pattern unification: an unknown applied to
distinct bound variables is solved, and any other equation waits. An
unknown of a value in the program is solved only by what holds where it
stands, not by what a `match` branch taught. Two stuck applications of one
defined function, with only erased unknowns, are unified argument by
argument: at once where every pair is equal, and otherwise as a last step,
the first such equation in the source first, never undone. Two applications
of one declared former are unified argument by argument
([Conversion and equality](theory.md#conversion-and-equality)). A function
defined by `match` whose branches give distinct constructor heads is
inverted: an application of it with an unknown argument, against a
constructor, takes that branch ([Decided equality](proofs.md#decided-equality)). An equation
still waiting when the definition ends is LUS2002 for the oldest unknown
left. What reads an unknown not fixed yet waits for it, and is read once it
is fixed, as where it stands; what still waits on it when the definition
ends says nothing of its own. What a statement decides for the rest of its
block is the exception, since that rest is read under it: whether a local,
or a value indexed in no place, has a cell ([A local with an
address](memory.md#a-local-with-an-address), [Paths](memory.md#paths)),
how a binding by a pattern takes its value apart ([`match`](#match), The
scrutinee), and where a write through a path of a local reaches
([Blocks](#blocks), Writes) are read where the statement ends, once what
the statement itself fixes is fixed: its parts, its expected type and the
stages at its end. What a loop carries of the locals around it is read so
where the loop begins, since its body is read under it
([`loop`](values.md#loop), Tokens). An unknown such a reading meets still
open there is LUS2002 for the oldest unknown left. So an unknown the same
statement fixes is read fixed, and one only a later statement would fix is
an error, which the type written at the binding mends.

**Holes.** `_` in place of an expression is a hole, found as a binder left out
is, and LUS2002 where nothing fills it. It stands only where the value given
is not in the program, as a binder left out that does not run; elsewhere it
is LUS2021, whatever fills it and before LUS2002, whose message gives the
value unification would: "write `head` here". `_` in the place of a token
is no hole (above): its type says so as it stands where the `_` is read
([Application](#application)). What a hole decides by its type alone, as a
type of one value or a function type into a goal, is in
[Decided holes](proofs.md#decided-holes).

## Inductive types

`type (params) { constructors }` is a type, or a former when it has parameters.
Inside it `Self` names the type being defined, and `type Name (params) { ... }`
binds the label `Name` ([Definitions](#definitions)). A constructor declares
its fields and, optionally, its result type, which is otherwise the type at its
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

**A record's constructor with no name.** In a `type` of one constructor the
name of the constructor may be left out, and it is then written with nothing
after the dot:

```
Point = type { (x: u64, y: u64) };
origin: Point = .(x = 0, y = 0);      // the type comes from where the value is expected
same = Point.(x = 0, y = 0);          // the type is said
.(x, y) = origin;
```

It is a constructor as a named one is: `public` before it exports it,
`type { public (x: u64) }`, and it may write its result type after its fields.
It writes its fields in parentheses even where it has none:
`Done = type { () }` is a record of no field, whose value is `.()`, and
`type { }` has no constructor. A constructor with no name is the only one of
its type: beside another it is LUS0001. Where a name is needed, in a message,
the model or a table of the compiler, it is called by its type: the
constructor of `Point`.

**A `type` inside another value.** A `type` that is not the whole value of a
top-level definition, one bound in a block or one written where nothing binds
it, as the type of a field, is a former over the names in scope it mentions,
and the names their types mention, in the order of the scope, before its
declared parameters. The binding, and `Self` inside, are the former at those
names, and a call never writes them. A hole in such a `type` is decided at its
end with the hypotheses in scope
([Decided arithmetic](proofs.md#decided-arithmetic)), and each local its
solution reads is a parameter too. A label on a `type` that nothing binds
names it in its own body only, as on any `type`. Two such types written
alike are one type, whatever their labels: a label is a name beside the
structure, and the names of the constructors and the fields are written
too. One that names a definition of its own cycle, as the label of the
`type` around it does, is a type of that cycle, as a named one is: its
shape holds what is being defined. Such a type belongs to no module:
every module may build its values and take them apart, so it holds no
invariant, which a named `type` does, and `public` before one of its
constructors is LUS0005.

**Parameters and indices.** A parameter is a *parameter*, the same variable
in every constructor's result as written, or an *index*. Once one is an
index the rest are. Inside the constructors only the parameters are names:
a constructor binds its own erased field for an index, as `Step` binds `k`,
and writes its result type: one that does not is the former at its
parameters alone, short of the indices, as a call with too few arguments
is ([Application](#application)).

**The result of a constructor.** The result type a constructor writes is
its `type`, `Self` or the name a forward declaration gives it, at the
parameters as written and at an index for each binder after them; any
other is LUS2001, with the `type` at its parameters expected. It is
compared as conversion compares it in the statement of the `type`, where
a definition of the cycle of the `type` does not unfold
([Termination](#termination), When a definition unfolds): after
`Tree: Type;` and `Again = Tree;`, the constructor
`Node(left: Tree): Again` of `Tree = type { ... }` writes no result of
`Tree`.

**The class of a `type`** is read from its fields
([Classes](theory.md#classes)). A mark before `type` states the class
instead:

- `ghost type` sets the class a binder holds it at when nothing is written
  there: every field `ghost`. A binder written `tracked` holds the fields by
  the table below, and inside a value held `tracked` a `ghost type` is read
  by its fields, at any depth. A field written `ghost` is `ghost` there too.
- `tracked type` is a token a module makes, with no bytes and no tag
  ([Private constructors](tokens.md#private-constructors)).
- `linear type` makes a resource of copyable data.
- `free type` is LUS2018 where a field is used once.

**A declared type.** A `type` that is the value of a definition with a
type, or of a name declared ahead ([Definitions](#definitions)), is a
former of that type: `Flag: Type = type { Up, Down };`, `Box: function (T:
Type) -> Type = type (T: Type) { (value: T) };`. Binder for binder the type
declared is the former's, each binder of the same mark and of the same
type, and it ends in a sort; else the definition does not fit its type
([Conversion and equality](theory.md#conversion-and-equality)). That sort
says three things of the `type`:

- its class, where `type` writes no mark, as a mark there would:
  `Flag: free Type = type { Up, Down }` is a `free type`, and under a bare
  `Type` the fields give the class. A `type` that writes a mark has the
  class the mark states, which must be one the sort holds, as any type
  where a sort is asked ([The class](theory.md#the-class)): `linear Type`
  holds a `free type`, and `free Type` holds no `linear type`;
- its level: the `type` is at the level of the sort or below, and so are
  its fields ([Universes](theory.md#universes)). `lowest ghost Type` holds
  no `type` with a field that holds a type;
- what a definition reads of it before the `type` is given, through its
  forward declaration: the type of its former and not its constructors,
  so the class the sort writes, or, under a bare `Type`, the class its
  fields give once it has them.

**Taking a value apart.** A field of class `c` in a value held at `m` is held
at:

| held at `m` | `c` is `free` | `c` is `linear` | `c` is `tracked` | `c` is `ghost` |
|---|---|---|---|---|
| `linear` or `free` | `free` | `linear` | `tracked` | `ghost` |
| `tracked` | `ghost` | `tracked` | `tracked` | `ghost` |
| `ghost` | `ghost` | `ghost` | `ghost` | `ghost` |

Building a value counts each argument of a constructor at the class its
field is held at there. A constructor's entries, and a pattern's, follow the
class of its type ([Application](#application), [`match`](#match)).

**Parameters left out.** A value parameter or an index left out of a
some-type is reached by its name, as a field is
([Application](#application)), so a value parameter or an index and a field of
one `type` sharing a name is LUS2037. A parameter that is a type is never left
out, and a field of its name hides it from the later fields, as in a tuple
type ([Tuple types](#tuple-types)).

**Positivity.** `Self` stands in a field only in a strictly positive
position: as the type of the field or the result of a function type, never
a parameter of one (LUS5004). The check is made after formers are unfolded,
over every type of a cycle of forward declarations, the types that mention
one another through the definitions they call being one cycle.

No type of the cycle stands in an index of the result of a constructor
(LUS5004). An index is compared and never held,
so positivity says nothing of it, and a function of the type there would tell
which index a value is at by whether the type has a value: with `f` giving
`.Yes` where its argument has one, `Make: Self(f(Self(.No)))` proves a
contradiction.

No type of the cycle stands in an argument of a type of the cycle in a field,
at a parameter as at an index (LUS5004): the reading of a cycle
in `model/` is one fixed point through the fields of its types, and none reads
it through such an argument ([What is trusted](README.md#what-is-trusted)). A
type held so is written as one more type of the cycle: in place of
`Forest = type { Make(trees: Wrap(Forest)) }`, with `Wrap` of the cycle,
`Trees = type { Leaf, Hold(held: Forest, rest: Self) }` and
`Forest = type { Make(trees: Trees) }`.

`Self` inside an argument of a former outside its cycle follows that former: a `type` by
whether its body uses the parameter only positively, so `List(Self)` is
accepted. A `type` uses a parameter positively where it stands in its fields
as `Self` may and in no index of the result of a constructor: the rule above
holds of a parameter as of `Self`. So `Equal` uses no argument but `T`
positively, since `Reflexivity` gives `left` as `right`. Its row at two
propositions is a pair of functions between them
([Conversion and equality](theory.md#conversion-and-equality)), and with
`Self` there, `Make(same: Equal(T = proposition Type, Self, Empty))` would
make a type that is its own negation. A declared former by its `#[polarity(...)]`
([What a type is made of](theory.md#what-a-type-is-made-of)): `Self` stands
in a `contained` argument as in a field, and anywhere in an `unused` one, which
no value holds. In a `positive` argument it is refused (LUS5004), as in a
`negative` or a mixed one: `model/` reads the meaning of a type by a fixed
point that goes through fields and not through such an argument, so a type
that holds itself through the `Get` of a `Trade` has no reading there
([What is trusted](README.md#what-is-trusted)). A binder the declaration does
not name is mixed. In an argument the walk enters, the parameters of a
constructor are not read, but its fields are.

**Under a `match` that does not reduce**, `Self` may stand in the branches
where no type of the cycle occurs in the scrutinee (nor in the types or
bodies of what it reads, and no constructor of one), in the type of the
`match` or in the hypotheses of its branches, it is no `match` on an
address, and each branch is strictly positive. Then no value being defined
chooses the branch. An application or a projection whose head is such a
`match` is read as that `match` with the application or the projection in
each branch. Any other stuck term that holds an occurrence is refused: a
variable applied, or a field of one, says nothing of how it uses its
argument.

```lus
(Pointer) = std.memory;

Kind = free type { Number, Nested };
Node: Type;
MailOf = function (k: Kind) -> Type { match k { .Number { u64 } .Nested { Node } } };
Node = type { (kind: Kind, box: Pointer(MailOf(kind))) };
```

**Through a definition that calls itself.** A call of a definition is opened
and its body read by these rules, whatever its arguments. A call of it inside
its own body is read by the parameters it uses positively: those that, with
each parameter a variable, stand only where `Self` may, found by starting
from all and taking away each that fails until none does. A local function
is read so too, in the scope it was made in: each variable of that scope it
reads is the value it was made with, which every call of it inside its body
shares, and each of its parameters is a variable. An argument for such a
parameter is checked by these rules; any other argument holds nothing being
defined. Where the body names a type being defined, or a parameter of a
`type` these rules read that a local function closes over, it is read once
more with each parameter a variable. So `Rose(count: Natural, children: Tuple(count, Self))`, with
`Tuple(n, T)` a `match` on `n` building tuples of `T`, is accepted. What a
definition gives is read as a type is: a record of types field by field, and
a family of types by its result, with nothing being defined in the type of a
binder. So what stands over a call of it inside its own body is read with
the call: a field of it holds what the call holds, a call of what it gives
holds what it holds where its arguments hold nothing being defined, and a
`match` on it is read as a `match` that does not reduce. Anything else over
it holds nothing being defined.

## Functions

- `function (binders) -> T { body }` is a function with a declared type,
  which `self` names in its body.
- `function name(binders) -> T { body }` also binds the label `name`
  ([Definitions](#definitions)).
- `function (binders) { body }` with no `->` is a function with no value:
  it gives a `Unit`.
- `function (patterns) { body }` is a lambda, whose types come from the
  expected type.
- `function () { body }`, with no binder and no `->` where nothing is
  expected, is a function with no value.
- `function (binders) -> T` with no body is a function type.
- `ghost function` and `tracked function` state the kind. The kind of every
  function, a type former's and a tracked function's included, is in
  [Three kinds of function](theory.md#where-marks-are-written), and the class
  of a function type in [The class](theory.md#the-class).

A `{` after the result type starts the body of the nearest `function`: in
`function (x: A) -> function (y: B) -> C { ... }` the body is the inner one's.
To give the outer one a body, its result type goes in a block or is named.

**The result.** After `->` a parenthesized list is a tuple type
([Tuple types](#tuple-types)), and a bare parameter name in it is a field of
that name and type. A tuple type has a bare entry nowhere else, and a bare
entry that names no parameter is LUS2036.

```lus
(Pointer, Access) = std.memory;

show = function (at: Pointer(u64), value: ghost u64 = _, read: Access(at, value, part = _) = _)
    -> (copy: u64, same: copy == value = _, read = _) {
    (copy = at.dereference)
};
```

A token taken and not named in the result does not come back: the body uses
it ([Classes](theory.md#classes)). A token that comes back changed is a field with its new
type. The body gives the fields it writes, and the others, declared `= _`, are
found where it ends: here `same` and `read`. Where the result is a tuple type
of class `tracked`, the body has no value and the result is found at each
exit; a call of such a function is a statement ([Blocks](#blocks)).

**A function with no value**, without `->`, gives `Unit`: its body has no
value, a call of it is a statement, and a token it takes does not come back.
What a call gives is a `Unit`, as a binding of it is. Where nothing is
expected of it, it runs, whatever its binders; where a function type is
expected, it has the kind of that type
([Three kinds of function](theory.md#where-marks-are-written)). So, where
nothing is expected, `function (r: Resource)` and
`function (r: Resource) -> Unit` are one type, since the second runs too, and
`function (n: u64)` and `function (n: u64) -> Unit` are two: the second is
erased.

**Lambdas.** A lambda takes its type, and whether it has a value, from context.
Where a binder of that type is of a type of class `tracked` that is not known
yet, the lambda is read once the rest of its statement is, the search for
tokens among it, since a token of the statement may fix it; one still not
known then is its environment (below). A pattern the statement binds, and
the rows of a `match` whose scrutinee holds the lambda, take the value apart
after that, so they open what the environment fixed.
Its parameter list is positional: each entry is a name or a pattern, and the
lambda names its binders as it likes, in the order of its type, whatever
kind of function it is: its list declares new names and gives none. An
implicit binder it needs is named at its place. A pattern is a binding by a pattern at
the head of the body ([Blocks](#blocks)), refused there where a value of the
binder's type may not fit it. A call through a function value writes the names of
its type there.

A lambda or a local function that runs captures erased variables only: a
mention of a variable of the enclosing scope held `free`, `linear` or
`tracked` is LUS4004. What it needs of the program it takes as binders, so a
function value is a code address and nothing of the program stands behind it.
A key is not a variable of the program
([Constants and keys](values.md#constants-and-keys)): a lambda may mention one,
and is compiled once per value of the keys. A lambda where an erased value is
expected is erased and only mentions what it names, of any class. A lambda for
a tracked function type lists the binders a call writes
([Application](#application)); every outer variable it mentions is erased
there, no outer token is used, its tokens are its binders and each reaches
exactly 1, and its result is found where its body ends.

**A lambda's environment.** A callee may take, beside a function binder, an
environment for the lambda it is given: a binder `Kept: tracked Type = _`, a
value `kept: Kept = _`, and a function binder whose type takes a `Kept`.

```lus
once = function (Kept: tracked Type = _, kept: Kept = _, step: function (kept: Kept) -> Kept) -> Kept {
    step(kept)
};
```

Where a call leaves `Kept` out, `Kept` is the tuple of the tokens of the scope
that the lambda's body uses, in the order it first uses them, and `kept` is
found by the search ([The search for tokens](tokens.md#the-search-for-tokens)).
The body's result is part of the body: a field the result leaves out, found by
the search, uses its token as a statement of the body does. The lambda reads them through that binder and captures no token.

**What no lambda captures.** A lambda captures no variable whose type
`Objective` refutes or does not decide ([`Objective`](proofs.md#objective)): an
`In`, an `Acquires`, a `Releases`, or a type with one in a field. Such a
mention, in the body or in what the checker solved there, is LUS4028, in a
lambda of any kind and in a local function of any kind. The lambda takes the
fact as a binder instead.

- What a lambda captures is a path, as a use is ([Records](memory.md#records)):
  naming `pair.n` captures that field alone.
- The type is judged by [`Objective`](proofs.md#objective), what is captured
  held at `ghost`, so a token in it gives no fact and counts as objective.
- A part that judgment does not decide, a type variable of any sort, an
  application of a variable or a stuck call, is asked of
  [`Capturable`](proofs.md#capturable).
- What the lambda binds inside counts as its binders do, and a mention in a
  type position is no capture: the type of a binder, of a lambda or of a
  local function, a result type, the motive and branch hypotheses of a
  `match`, and the types of a `cast` and the family of an `ap`. A hole
  decided inside mentions only what its goal and its hypotheses mention
  ([Decided arithmetic](proofs.md#decided-arithmetic)).

So a function value is objective, and goes to another thread as it is.

**Capture by the result.** An erased lambda, of class `ghost`
([Where marks are written](theory.md#where-marks-are-written)), whose result is
objective, decided under its binders with the facts in scope there, as any
judgment is ([`Objective`](proofs.md#objective)), may capture anything of its scope: it
holds at every view, since its argument and its captures hold at the join of
the view it is used at and the view it was made at, and what it gives holds at
every view ([Atomics](concurrency.md#atomics)). So a refutation, `Not(P)`,
captures freely. A lambda that runs captures by the rules above even where it
gives a proposition, since it acts at the view of the thread that calls it.

```
// in scope: seen: In(v), and a token At(At(Inner, v), w)
atomic.at_step(step = function (held = stamped) {
    atomic.at_elimination(saw = seen, kept = stamped);    // error: `seen` is an `In`, a fact of the thread that holds it (LUS4028)
}, Q = Inner);
```

**`self` in a lambda.** A lambda binds no `self`: inside it `self` is the
innermost enclosing `function`. What a call of a loop's name inside a lambda
is, is in [`loop`](values.md#loop).

## `match`

`match e { branch* }` is the dependent eliminator. A branch is a pattern and
a block ([Blocks](#blocks)); there is no `=>`, no `,` between branches, and no
written result type. In each branch the indices of the scrutinee's type are
unified with the constructor's result type, and the equalities found are
applied to the whole context (Agda style, with the K rule). A `match` with
no branches is allowed when no constructor that can be built fits: `match e { }`
with `e: Empty`, and `match c { }` with `c: Loop` of `Loop = type { Again(next:
Self) }`, whose one constructor is never built ([Rules](theory.md#rules),
rule 5).

**Unification.** The indices give a list of equations, left to right. Each step
takes the first equation that a rule fits, reading each side in weak head
normal form ([Conversion and equality](theory.md#conversion-and-equality)) and
up to conversion; a proof that
[Decided arithmetic](proofs.md#decided-arithmetic) decided is read by its goal.
The rules, in the order they are tried:

- Two sides that convert: the equation is dropped (K).
- A variable against a term that does not mention it, both of one type,
  where the variable is a field of the constructor or a local with no
  definition: it is solved, and the solution applied to the other equations
  and the context. Of two variables, the one bound later is solved. A term
  mentions the variable too where the type of a variable of the term, bound
  after it, does: the two would have no order.
- An equation at a type of one value (a claim, a token whose former states
  `OneValue`, a constructor of a type with no other and no field, or a tuple
  of those) is dropped
  ([Conversion and equality](theory.md#conversion-and-equality)).
- A variable against a term that has it under constructors only: no unifier.
- One constructor applied twice, or two tuples of one type: an equation per
  pair of fields, appended in order. A closed `Natural` counts as `.Zero`
  or `.Successor`.
- Two different constructors of one type: no unifier. Two constructors of
  two types fit no rule.

The last three read a type whose values are one exactly where one
constructor builds them of equal fields
([Conversion and equality](theory.md#conversion-and-equality), Quotients).
A quotient is not one: two of its equal classes may hold two related values,
so no rule takes `.Class` apart, tells it apart, or finds a value under it.

Every rule asks first that the two sides of its equation have one type, up
to conversion: an index is at the type its binder has under the indices
before it, on each side, so an equation after one that is left may be between
two types, and no rule fits it. The scrutinee against the constructor over its
fields is the last equation, read once the indices are all decided: a name is
so refined, a value written with a constructor gives each field, and any other
scrutinee leaves it.

No unifier omits the constructor, whatever was left open before it. When no
rule fits, the equations left are hypotheses of the branch with no name,
`Equal(natural_sum(a, b), .Successor(n))`, in order; one whose two sides have
different types is dropped. In a branch with an equation left, the fields are
bound and the scrutinee is not refined. The same procedure answers rule 5 of
[Rules](theory.md#rules) and the question of [No size](proofs.md#no-size).

The type of the scrutinee, read at its head, is a `type` or a tuple type, or
an address of one (below). Any other, a declared type, a sort, a function
type or a variable, has no constructors to look at (LUS2013).

So coverage is unification and rule 5 of [Rules](theory.md#rules): a
constructor that unification omits needs no branch, nor does one that is never
built, read under the variables unification defined, and every other one does
(LUS2014). A tuple type has no constructor of a `type`: `match t { }` is
LUS2014, and a field of it of a type no constructor of which can be built is
refuted by the `match` on that field. A branch for a constructor that
unification omits is accepted and is no code: its fields are bound as the
constructor declares them, and the equations of its indices with those of
the scrutinee are its hypotheses, which contradict. It is checked as a
branch where code runs, at the expected type with the scrutinee read as
its constructor, as every branch is, and it never returns, since no value reaches it: a
call that is no term stands in it, a value used once is used at most once
in it, and it need not use what the other branches use. So a `match` reads
alike where its scrutinee is a variable and where its value is known: the
rows of a function on any value stand at each value, and `match
Choice.Left { .Left { give(t) } .Right { give(t) } }` stands as `match
choice` with the same rows does. A row that earlier rows already cover is
accepted, and is no code.

**A branch that contradicts.** Where the hypotheses in scope contradict
([Decided holes](proofs.md#decided-holes), Contradiction), a block of the
branch has a value of every type: a body left empty there is that value, and
so is `absurd()` of the prelude, whose erased `Empty` binder is a hole the
contradiction decides. It compiles to nothing (rule 5 of
[Rules](theory.md#rules)), and its class is not known, so it stands in a type
and in an erased function too (rule 6 of [Rules](theory.md#rules)).

**The scrutinee.** The scrutinee is a statement of its own, as the value of a
binding by a pattern is ([Blocks](#blocks)): what its statement fixes where it
ends is fixed before the rows take it apart, the requests that wait for that
end ([The search for tokens](tokens.md#the-search-for-tokens)), the defaults
of the binders it leaves out, and the environment of a lambda in it
([Lambdas](#lambdas)). A binding by a pattern reads the type of its value there, and an unknown
still open in what it reads is an error ([Application](#application),
Unification).

**The motive.** The result type is the expected type. With none, it is an
unknown made outside the `match`, which a branch solves when the type of its
value mentions nothing the branch bound or refined; otherwise the error is
"cannot infer", and the binding declares its type.

**Refinement.** In each branch the scrutinee is its constructor in the whole
context. A name or a path is refined as it stands. A name of the top level
has its value, which no branch changes: its occurrences in the expected type,
as written, are read as the constructor, as those of an expression are
below, and a branch no value reaches is checked at that type too. An
occurrence is a name, a path or a value that waits: a constructor written out
is a value form, and the same constructor in the expected type is no
occurrence of it, so `match Flag.A` at `F(.A)` checks its branch `.B` at
`F(.A)`. Any other expression `e`
is first a binding with no name: its occurrences in the expected type are
read as that binding where the abstracted type still checks (where it does
not, a type mismatch names what stayed unrefined), and in the branch the
binding is the constructor, not its value. A name bound to a value is that
value ([Blocks](#blocks)), so after `B = pair(n).bottom;` the branch
`.Successor(b1)` of `match B` refines `pair(n).bottom` too. A call that is
no term stands in no type; a hole reads it as the call, with the hypothesis
of the branch ([Decided arithmetic](proofs.md#decided-arithmetic)). Where the
expected type is an unknown, the `match` waits for it; where its statement
ends with it still open, that unknown is the motive, as where none is given.
An unknown inside the expected type holds no occurrence of the scrutinee.

**A known value.** Where the scrutinee is a binding whose value computes to
the constructor of the branch, or to a tuple, each field the branch binds is
that field of the value, not a new value: after `s = Natural.Successor(x);`
the branch `.Successor(p)` of `match s` has `p` as `x`, and a closed
`Natural` above zero is `.Successor` of its predecessor. Any other scrutinee
binds its fields as new values.

**The hypotheses of a branch.** A branch has, after its fields, an erased
hypothesis with no name for each equation its unification left, in order,
`Equal(left, right)` at the type of the two sides. The scrutinee against its
constructor is the last equation: where the scrutinee `e` is no name the
branch could refine, the branch has `Equal(e, .C(fields))`. Where the
unification solved it, `e` is `.C(fields)` in the branch by conversion, and
`.Reflexivity` proves the equation: there is no hypothesis to bind. A branch
for a constructor that unification omits has the equations it began with,
those of the indices and then of the scrutinee. The branch of every other
constructor, `_ { }`, has one for each constructor with a branch of its
own, that the scrutinee is no value of it: `function (fields,
Equal(e, .C(fields))) -> Empty`, the fields at the type of the scrutinee.
Of a `type` with an index `.C(fields)` is of the type at its own indices,
so the equation is of the indices and the value together: `function
(fields, Equal((i, e), (j, .C(fields)))) -> Empty`, with `i` the indices
of the type of `e` and `j` those the constructor gives, at the tuple type
`(k: I, value: T(k))`. `Equal` and `Empty` here are those of their roles
([Roles](library.md#roles)), whatever the file binds those names to; a run
where no declaration plays them states no hypothesis. The hypotheses are read
by a binder left out ([Application](#application)),
[Decided arithmetic](proofs.md#decided-arithmetic),
[Decided equality](proofs.md#decided-equality) and the casts of
[Equal types](proofs.md#equal-types). A field matched by `_` or left out gets a
name the program cannot write, so a hypothesis can mention it. A hypothesis is
about the value the scrutinee had before the branch: a write in the branch
does not change it. A binding by a pattern with `else` leaves the hypotheses
of its pattern to the rest of the block.

**Usage.** A `match` on a value in the program is one use of it, whatever its
constructors; each field it binds is held at the class of
[Inductive types](#inductive-types). A scrutinee that is a call that is no term
is bound first ([Blocks](#blocks)). A catch-all branch does not take the value
apart: its name is the scrutinee, and where the scrutinee is used once the
one use is the branch's to make, through that name. Usage is counted per
branch, and the branches agree.

A `match` with no branches agrees with any usage and any tokens: control
never gets past it. A branch that ends in one is a path like any other up to
there, and only what it leaves unused at that point is excused, what is left
of a value that ended the path before it among it (below). A `match`
whose every branch never returns excuses what all of them leave, and the
tokens they took are owed to no one.

**A path that has ended.** A value of a type no constructor of which can be
built has none ([Rules](theory.md#rules), rule 5), so a path that holds one
has ended. The end of a path whose value is such a value, or holds one in a
field at any depth, is an end control never reaches: an `external` that gives
one does not return, as `exit` of the library, which gives an `Exited`. The
value is made, and what making it reads counts, but it is never given: a token
it asks that no token answers is owed to no one, and the values used once,
tokens and cells of locals in scope there are excused. The end of a path is
the last expression of a block, of a branch, of a branch after `else`, and an
exit of a loop ([`loop`](values.md#loop)). Elsewhere such a value is held at
its class ([Classes](theory.md#classes)): `exit(status = 1);` drops a value
used once, which is refused, and so is a record bound by a pattern that holds
such a field where the block ends with that field unused. A `match` none of whose branches
returns, after it, excuses what is left of it, as of any other value.

**A `match` on an address.** `match p { ... }` with `p: Pointer(T)` takes
apart the value in the cell at `p` where it lies. `T` is a `type` (LUS2013
otherwise, as above).

- It reads the tag ([No size](proofs.md#no-size)), and nothing else, through
  the access at `p`, at any part, with the content `.Initialized(v)`; a content
  no step brings to `.Initialized` is opened first
  ([The search for tokens](tokens.md#the-search-for-tokens)). With no access at
  `p` it reads the tag through a shell, where [A variant in a cell](memory.md#a-variant-in-a-cell)
  allows it. It takes nothing: it is a [look](tokens.md#a-look) where code
  runs, so the access is in hand where the load runs, taken by no use on its
  path before it. In an erased position it reads the value the access's
  type names, and nothing of the access.
- The scrutinee is `v`, erased. Each branch refines `v` with
  `Equal(v, .C(fields))`, so the access states `.C(fields)` there. A `v`
  that is not a name, a path or a constructor is LUS2013: no branch could
  say which constructor the cell holds.
- The fields bound are those of `v`, held at `ghost`. A field in the program
  is reached in place by its path, `p.f` ([A variant in a cell](memory.md#a-variant-in-a-cell)).
  A catch-all branch names the address, the scrutinee as written: in
  `other { match other { ... } }` the inner `match` is on the address again.

It is one load of the tag and a jump; where `T` keeps no tag, no
instruction.

**Tokens.** The ends of the branches of a `match` are a meeting ([Where paths
meet](#where-paths-meet)): the tokens and the written locals of every branch
that falls through meet there. A `match` adds to that rule:

- Where the scrutinee is a variable, a part that the branches leave different,
  of a token or of a written local, is the `match` of the scrutinee over what
  each branch leaves, and a later `match` on the same variable reads it back.
  On any other scrutinee it is an erased value with no name.
- A written local has, after the `match`, the value the branches agree on, or
  that `match`; its type is the local's ([Blocks](#blocks), Writes).
- A branch that never returns gives nothing to the meeting (above).
- A branch that ends in a `loop` owes what the loop owes first
  ([`loop`](values.md#loop)), then what it leaves, at each exit; so do the
  branches after `else` of a binding with exits. A branch that ends in a call
  of a loop does not fall through: it owes what that call owes.

**Patterns.** The entries of a pattern are read as the entries of a call to
its constructor ([Application](#application)): in the order of the fields,
each by its place, and an entry before one for a field declared earlier is
LUS2058. Of a type that runs each field stands under its name,
`name = pattern` or the bare `name` that binds a variable of that name:
`.Some(value = x)` or `.Some(value)`, and `.Some(x)` is LUS2059. Of an erased
type a field is read by its place, `.Prepend(head, tail)`, and may be named
in its place. A field left out is skipped, in order. An implicit field is
left out or given by name, and `name = _` leaves a field out. `(name)` alone binds the field of that name,
whatever its class. An entry that names no field is LUS2009, and a name one
pattern binds twice is LUS1007.

- A field left out stays in the value, reached by path
  ([Records](memory.md#records)).
- A `tracked` field, or an erased one, left out comes into scope with no name,
  as what a call used as a statement leaves ([Blocks](#blocks)).
- A pattern with every entry left out is bare, `.Yes`, and `.()` where the
  constructor has no name.

A constructor in a pattern is `.name`, or `.(...)` where it has no name (no
look-through, [Application](#application)). A bare name is a variable. A
variable or `_` as a whole branch is a catch-all, and it refines nothing.

**Rows.** Branches are rows tried in order. Patterns nest, and `p | q`
binds the same names at the same types in both (LUS2056). The core sees one
level: the checker writes a tree that tests, at each step, the first place
in reading order where the first possible row has a constructor. A value no
row takes is LUS2014, and the error writes it as a pattern. A row reached on
two paths has one body, checked once with its names as variables, whose
type names nothing a path has of its own (LUS2056); on each path it has, as
a hypothesis, that the scrutinee is none of the earlier rows made only of
constructors, where that path proves it.

**A `match` on a quotient.** A value of `Quotient(T, Related)` has one branch,
`.Class(value = x)`, which owes that related values give one value: `function
(a: T, b: T, related: Related(a, b)) -> Equal(R, branch(a), branch(b))`; where
`R` depends on the class, `Equal(R(.Class(b)), cast(R(.Class(a)), R(.Class(b)),
ap(R, .Class(a), .Class(b), .Step(related)), branch(a)), branch(b))`. Where `R`
is a proposition it owes nothing. The proof is a local of that type in scope,
or one that gives it at `a`, `b` and `related`, or else a hole
([Decided holes](proofs.md#decided-holes)); it is erased, and no computation reads it. A binding by
a pattern on a class has no branch to show this of: where the block gives
data, the class is read by a `match`, and such a binding is LUS2060.

**`as`.** `pattern as name` names, refined, the whole value the pattern to its
left takes apart; it nests and works in bindings. Using the name is one use of
every field ([Records](memory.md#records)), so a field used once cannot also be
used on its own.

## Blocks

`{ stmt* [expr] }` is a block. A last expression without `;` is its value, with
its type; a block that ends with `;` or a binding, or is empty, has none. A
last expression that has no value itself (a `match` or `loop` whose branches
have none, a call of a function without `->`, a call of a loop) needs no `;`. A
`match` used as a value has a value in every branch, and they agree; a `match`
with no branches agrees with both uses, as does a branch that ends in a call
of a loop ([`loop`](values.md#loop)).

A block with no value where a `T` is expected is the value of `T` with every
entry left out ([Application](#application)): the tuple of a tuple type, or
the one constructor of a `type` that has one, `.()` of `Unit`, each field
found as a binder left out is. This holds of every block with no value: a
body, a branch, and what a loop gives at an exit ([`loop`](values.md#loop)).
So the body of a function `-> Unit` ends with `;`, and a body whose result is
a tuple type of class `tracked` has its fields found there
([Functions](#functions)). A type with no such value, one with several
constructors or none, a function type, a type not known, is LUS2012 (drop the
`;`, or add one), except where the hypotheses in scope contradict
([A branch that contradicts](#match)). Where nothing is expected, a block with
no value is the value of `Unit`. A block with a value that is no `Unit`, where
the `Unit` of a function with no `->` is expected, is LUS2027 (add a `;`, or
`-> T`).

`{ x = e; rest }` binds `x` for the rest of the block. Evaluation is in textual
order, the only sequencing construct. The binding is transparent: the checker
may unfold it. The exception is a value that is, or runs at any depth, a call
that is no term: its name is then a new value, known only by the call's result
type (rule 6 of [Rules](theory.md#rules)). A binding is not recursive. It
makes a new local, which may take the name of a local, a parameter or a
top-level name in scope and hides it to the end of the block; what named the
old one still names it. A write that reaches past the block is `mutable x =
e;` (below).

**Writes.** `mutable path = e;` is the only write. Through an address, or on a
local with an address, it writes a cell and asks its whole access
([A local with an address](memory.md#a-local-with-an-address)). On any other local it rebinds the name for the
rest of the block, to a value of the type of the local it hides (LUS2001
otherwise). Which of these a path reaches is read from the type of the local where
the write's statement ends ([Application](#application), Unification). Inside a `loop` or a part that writes, that type reads the
current value of each other name the loop or the part writes, so the names
written form a telescope ([`loop`](values.md#loop), Written variables). A top-level definition is never written (LUS2040); a cell of
static memory is written through its address. A write in a `match` branch
reaches the enclosing block ([`match`](#match)); one in a `loop` to a local
bound outside it makes the local a written variable of the loop
([`loop`](values.md#loop)).

A write in an erased position (the value of a binding written `ghost`, an
argument for a `ghost` binder or a type) changes nothing after it, since
what is erased does not run: a write there to a local bound outside it is LUS4030.

**Bindings.** `name: T = e;` declares a type; a mark at the head of `T` is the
binder's ([Where marks are written](theory.md#where-marks-are-written)). The
value runs once, and what flows into the binder (a variable, a path, the value
a block or a branch ends in) is counted at the class of the binder by the
tables of [Classes](theory.md#classes), so `y: u64 = z` with `z: linear u64`
uses `z` as `plus(z, z)` does. Without `ghost` the value is code whatever the
class of its type: a call there runs, and a `match` there on a value in the
program takes it apart, each counting what it is given by its own binders and
patterns. Written `ghost`, the value is an erased position, where nothing is
counted. Only terms stand there, so a call that is no term is not there (rule
6 of [Rules](theory.md#rules)), and it is erased or tracked code, so nor is
what may not end ([Termination](#termination)).

A statement `e;` discards its value: a `linear` value is a usage error, and a
`free` or `ghost` one is dropped. A call used as a statement, or bound by a
pattern that leaves them out, puts each `tracked` field and each erased field
of its result in scope with no name, and so does a statement `e;` whose value
is erased. A goal form of [Decided arithmetic](proofs.md#decided-arithmetic)
is then a hypothesis, a fact is found by its type, and a token with no name is
found as a named one is
([The search for tokens](tokens.md#the-search-for-tokens)).

**A call that is no term** inside an expression is bound in front of its
statement, left to right, under a name the program cannot write (as an operator
is, [Operators](values.md#operators)). Its requests are answered where it
stands and asked for the last time right after it
([The search for tokens](tokens.md#the-search-for-tokens)). So an action may be
an argument, the head of a path or a scrutinee. A path on it, `give().made`,
takes that field, and its other `tracked` and erased fields come into scope
with no name, as from a pattern that leaves them out.

A block, `match` or `loop` inside an expression that changes an outside
local, uses an outside token, gives a new value, or holds a call of a loop is
bound in front of its statement in the same way, in the order the statement
runs: the parts of the statement written before it are bound before it, and
read what was there before it ran. `y: Natural = x + { mutable x = a; x };`
adds the old `x` to `a`.

A type written for the name a statement binds is the type of that name, read
where the name comes into scope, after the statement ran: it names each
outside local a block, `match` or `loop` of the statement writes as that part
left it. In `done: (zero: count == 0) = { mutable count = 0; (zero = _) };`
the hole is asked over the new `count`, and `done.zero` is over `count` as it
is after the statement. Where the part is the value bound, each of its ends
gives its value at that type read over what the written locals hold there, and
an end whose value is itself a block, a `match` or a `loop` gives it so at
each end of that part: in
`done: (zero: count == 0) = match side { .Here { loop step { ... } } ... };`
each exit of `step` gives its proof over `count` as it is there. The
type of the local a write rebinds is read so too: in `mutable x = { ... };`
the new `x` has the type of the local it hides over what the block left of
the other names written (Writes, above), and each end of the block gives its
value at it. To
keep a fact of the old value, name it first: `before = count;`. A type
expected of a part by anything else, as the type of the result of the
function or of a binder of a call, names what was bound before the part ran,
and no end reads it again: in
`holds(n = count, zero = { mutable count = 0; _ })` the hole is asked over the
old `count`, which `n` holds.

`constant` is [Constants and keys](values.md#constants-and-keys).

**Patterns in a binding.** `pattern = e; rest` is
`match e { pattern { rest } }`, accepted when exactly one constructor can
unify with the type of `e` (LUS2014 otherwise). `pattern = e else { branch* };
rest` is `match e { pattern { rest } branch* }`: the branches after `else`
cover the other constructors, and each is a value of the enclosing block.
The rest runs to the `}` of the block, its end included: where the block has
no value, the `match` is its last expression, and a branch with no value is
the value the end of the block makes, with the names the pattern binds in
scope. Everything of [`match`](#match) holds of both.

### Where paths meet

A **meeting** is a point where paths join with their
tokens and their written variables. The end of a block is a meeting of one
path. The ends of the branches of a `match` are one ([`match`](#match)). The
entry of a loop, each call of its name and each exit are one
([`loop`](values.md#loop)). Each states only what it adds to this rule.

- **Tokens leave.** A token in scope at a meeting leaves as a token of the
  scope outside, whether a local named it or not, or in the value. A token
  whose type names nothing of the path, a `Heap`, leaves as it is.
- **Each path is asked.** Each path is asked, at its end, for the tokens the
  others leave, as a call asks a found binder
  ([The search for tokens](tokens.md#the-search-for-tokens)). An outside token
  still unused on a path is that token, not another of its type. Where no
  token answers, the token of its former that keeps the most of it does: each
  part that another token of that former has the same as the request, it has
  the same too. A token one path leaves and another does not is LUS4023, and
  so are two that keep as much.
- **Parts that differ.** The parts of a token's type that differ between the
  paths are opened. The types are compared from the top, each before any
  definition in it is unfolded. A part that is the same on every path, by
  conversion and by [Decided equality](proofs.md#decided-equality), is kept.
  Where every path has one head, a type former, a constructor, a definition
  applied or a stuck `match`, their arguments are compared in turn. A part
  under a binder, in a lambda, a function type or a branch, is compared whole.
  Any other part is opened, an erased value each path gives. The former of the
  token is never opened. A part whose type names an opened part is opened with
  it, and parts that hold one value at every end, in one token or several, are
  one. A part that is, at every end, the token that leaves there in one place
  is that token as it leaves, and is not opened: what leaves a meeting is a
  telescope, the type of a token naming those before it, as the type of a
  found binder names the binders before it. A `Shell` whose `taken` names, on
  each path, the `key` cut beside it leaves naming the `key` that leaves. This
  holds of every token, an access and the
  `Effects` alike, and the order in which the paths are met changes nothing. A
  token `Count(n + 1)` on one path and `Count(n + 2)` on another comes out a
  `Count` of an erased count.
- **Cycles.** A part that a step waits on, and whose value waits on that
  step, is opened. A step that cannot wait, one that takes a value apart
  where it stands, does not wait on a part of a loop's head: it keeps it
  ([`loop`](values.md#loop), The carried type).
- **What waits.** A decision read where paths meet presses what it waits
  on, as a request on a path that waits is pressed there
  ([The search for tokens](tokens.md#the-search-for-tokens), A request that
  waits): the equations it waits on are unified as a last step
  ([Unification](#unification)) and the defaults it waits on are given. One
  that still waits on an unknown then is not proved there, whatever a later
  part fixes: a part whose sameness waits is opened, and a path whose
  hypotheses wait to contradict, or whose value waits to be of a type no
  constructor of which can be built, is reached, and asked what every path
  is asked. A meeting is decided once each of its ends is walked: where the
  split of a `match` waits for the end of its statement, so does its
  meeting.
- **What only a path has.** A token whose type names what only one path has,
  where no part opens it, a type that is no former called on arguments, does
  not leave: "give it in the value" (LUS4023).
- **Logs.** A former may declare that an index is a **log**
  ([Definitions](#definitions), `log`): it grows only by the operation `join`
  of a monoid, a value of `Monoid` of the prelude with its unit and the laws
  of the unit and of associativity, as an `ArrayList`'s items grow by
  `with_last`. A log that grows at its front, as the `Effects` grows by
  `append` of what is done before what was, gives the opposite monoid,
  whose `join(a, b)` is `append(b, a)`. At a meeting where such an index
  differs between the paths it is carried as `F(join(t, entry))`, with `t`
  the index where the paths began, of the token of its former there that
  the token stands for, and `entry` a part as any other: on each path,
  what the path added to `t`, found by taking `t` off the index the path
  reaches, after reading the laws. A path whose index does not hold `t` so
  is LUS2001. A token that no token of its former live where the paths
  began stands for has no `t`, and its index is a part as any other.
- **The trace.** The `did` a result asks with `Effects(append(did, done))`
  ([The trace](library.md#the-trace)) is found by the same taking off. Nothing
  is inferred across functions.

**The end of a path.** A path ends at the `}` of its block, at the end of a
branch, where a branch after `else` gives the value of the block around it,
and at a call or a `break` of a loop. Every end does the same, in this order:
its value is made; then the scope it leaves closes, the last bound first,
each access a `Frozen` thawed there frozen again
([The search for tokens](tokens.md#the-search-for-tokens), `Frozen`) and
the cell of each local with an address bound there ended
([A local with an address](memory.md#a-local-with-an-address)); then the
value is given. A path that leaves a statement before the statement ends
closes what the statement holds as its end would, so what a statement thawed
is frozen again on every path out of it. A value used once with nowhere to go
is never used ([Classes](theory.md#classes)): an `Allocation` left there is a
leak.

## Termination

Code ends. Every recursion and every loop goes down by a list (below) or by a
measure ([How it ends](values.md#loop)), or each turn of a loop waits on a
signal ([Waits](concurrency.md#waits)) or does an observable event, as a
server loop does ([How it ends](values.md#loop)), unless a `loop` says
`unbounded`. The
core accepts one kind of recursion: structural recursion on an inductive
argument.

**Structural.** A function recurses on a **list**: parameters of the
function, and ranks, which are numbers the checker gives. Every recursive
call is smaller: at the first place of the list where its argument is not
the parameter itself, it passes a piece of that parameter. A **piece** is a
variable a pattern bound while taking the parameter, or a piece of it, apart
(in a `match`, a binding or a path), or a piece of function type applied to
any arguments (`fuel.below(less)`). The parameter itself applied is no
piece. The argument is read by its value: a binding of a piece is a piece,
and so is what a tuple, a constructor or a call computes back to one, as
`pair.first` of a pair built over a piece. A value built over a piece, and a
call that does not compute, are no pieces.

In a cycle of forward declarations each function has its own list, and
every call in the cycle is smaller by the lists of the caller and of the
callee read together: at each place the callee's parameter is passed the
caller's, or the two ranks are equal, up to one place, where it is passed a
piece or the callee's rank is lower. So each function may go down on
another of its parameters, and a call may pass every parameter as it is
where the function it calls goes down before it calls back. Which lists the
checker finds changes nothing. A definition accepted by its lists is kept as
written.

Every occurrence of `self`, a label, or a forward-declared name in its own
cycle is a call: the name is not a value there (LUS5001). This holds wherever
the name stands: in the body, in the declared type of a member, in a type
written in either, and in what the checker writes, as the parameter of
`.Shown` that the type expected gives. An erased position is no
exception, since conversion computes inside types and there unfolds what it
meets. A declared type that is a function type as written is read as the body
is: its binders are the parameters, at the positions of those of the function
the body is. So a lemma about a function may be in its cycle, its type calling
the function at the parameter as it is and the function calling the lemma at
a piece. A definition whose cycle is whole (below) is mentioned as any name.

**A measure.** Where no list goes down, the checker infers a measure, for
every definition that calls itself, alone or in a cycle: at the top level or in
a body, erased or not ([How it ends](values.md#loop)). With none it is LUS5005.
A descent that no measure the checker reads shows asks a written fuel: one
that only two parameters together show, as `merge(right, rest_of_left)` by the
sum of two lengths, and one through a lambda given to another function, as
`map(children, function (child) { self(child) })`, which is no call of the
name. The second is also written as two functions of one cycle.

**When a definition unfolds.** The **cycle** of a definition is whole at
the statement that writes the last body among its own and those of every
definition of its block that it mentions, in its body or its declared
type, itself or through others. From
the next statement on it unfolds, in its block as outside it. Before, it
does not, since it is not known to end: inside its own body, and in a
statement of its [block](theory.md#universes) written before the last of
those bodies, a call of it is compared as it is written. A statement
between a declaration and its definition that the cycle does not mention
back is no part of the block: it stands after it, and the definition
unfolds there; in the stretch of a declaration a table reads
([A stretch](tokens.md#traits-and-instances)) it is part of the block. A call of a function whose list holds a
parameter does not unfold where the argument at such a parameter is a
projection or an application of a variable, alone or under further ones:
the call would go down without taking a constructor apart, and so would
the next. So a function with a fuel computes on a fuel that is known, and
`ackermann(.Zero, n)` computes for a variable `n`.

**Fuel.** A fuel is a value of the `Accessible` role
([Roles](library.md#roles)): the accessibility of an order, whose one
constructor gives the fuel of every value below, and has only `ghost` fields,
so code that runs may take it apart (rule 5 of [Rules](theory.md#rules)) and
nothing of it remains at runtime. A function that calls itself with
`fuel.below(less)` recurses structurally on its fuel. A written fuel is a
parameter with a default, so a caller leaves it out, and is part of the
function's type; a fuel the checker infers ([How it ends](values.md#loop)) is
not. Such a function does not unfold on a fuel that is not known (above). What
each fuel of the library proves is in its file.

```lus
log2 = function (n: Natural, fuel: Accessible(Less, n) = every_natural_is_accessible()) -> Natural {
    match n {
        .Zero { 0 }
        .Successor(m) {
            match m {
                .Zero { 0 }
                .Successor(k) { 1 + self(n = half(n), fuel = fuel.below(_)) }
            }
        }
    }
};
```

**May not end.** A definition **may not end** when it has an `unbounded` loop
or mentions a definition that may not end; a mention is enough, a call is not
needed, and a binding of it to a local is one. The checker works it out from
what the definition writes, so it holds of a definition that failed too. Such a definition runs and code that runs
calls it freely, but it is opaque to the checker: never unfolded, never erased,
never in a type, never a proof, and a `constant` that reaches it is stuck
([Constants and keys](values.md#constants-and-keys)). A mention of it, or an
`unbounded` loop, in an erased position, a binding written `ghost` included,
or in a tracked function is LUS5003, which names the loop. A thread enters an
`unbounded` loop, and calls its name, only while it owes nothing
([Waits](concurrency.md#waits)): the entry of the loop asks the search for
the `Obligations` of the thread with nothing owed, `Obligations(_, .Nil)`,
and the loop carries it as a token it takes at its entry, so each call of
its name asks it again as it was ([`loop`](values.md#loop), Tokens). A
thread that owes a signal, and a function that holds no `Obligations`, has
none to give: it is LUS4018. So a function that enters one takes the
`Obligations` of its thread with nothing owed as a binder, `= _`, and a
caller that owes has none to give it. A binding not
written `ghost` whose value may not end runs where it is written, whatever the class of its type:
`never: Empty = loop forever unbounded { forever() };` proves nothing to the
lines after it, which are never reached.

**In a record.** A name held in a field of a constructor or a tuple runs
nothing (rule 6 of [Rules](theory.md#rules)): a record that holds what may not
end ends itself. What may not end is followed through the
values that hold it: a definition's value and a function's result hold what
their bodies write in their fields, at any depth and over all branches, and
what a call they give back holds.

- Where code has to end (an erased position, a `constant`), such a record
  stands as an argument of a type former and as the base of a projection
  of a field that ends. A projection of a field that may not end, or the
  record anywhere else, is a mention (LUS5003). So with
  `make = function (x: u64) -> Ops { .Ops(forge = forge, size = x) }`,
  `make(x).size` stands there and `make(x).forge` does not. The argument of
  a key is computed as a `constant` is, so such a record given to a key is a
  mention there.
- Where it runs, a call through such a field is a call of what may not end.
- A binding is transparent: a local bound to such a record, or to a
  function that may not end, holds what the value holds, and is read as
  the value where it is mentioned. So `f = wait;` is a mention where it
  stands, and `f` given to a key or to a binder whose type calls through
  it is LUS5003, as `wait` given there is.
- A field declared of a function type that runs and takes or gives a value
  used once counts for none of this: a call through it is no term and never
  stands where code has to end. The type is read as the constructor
  declares it, so a field of a parameter type `G` is never such a field.
  A projection of it is still a mention of what it holds. A definition
  that runs and mentions the record may call such a field, so there the
  mention counts every field; one that is erased or tracked counts it as
  an erased position does.

## Modules and visibility

A file is a module. `public` exports a name. `public` on a type exports the
type, opaque outside (no construction, no `match`); `public` on a constructor
exports that constructor, with a name or without, `type { public (x: u64) }`.
Where a module may open a value that holds tokens, or build one, is in
[The search for tokens](tokens.md#the-search-for-tokens) (LUS4022), and a
client calls a function of the module. A field path reads a field that is
copied through any constructor; one that takes a field used once out of a
value whose constructor is not visible is LUS4022 too, and so is one whose
field has a class not known there, as a field of a type parameter.

**Roots and paths.** Each root given to the compiler is a named directory,
`luminus check --root std=library --root app=src src/main.lus`. Root names and the
names bare in every file (below) form a scope outside every file, which a
definition or local of the file hides. A path from a root is
`root.folder.file`, folders then a file `name.lus`; a path that ends in a
folder or names a missing file is LUS1002, with the directory looked in. A
name that a statement of the top level writes, the name of a definition or of
a declaration and each name of a pattern on a module, hides a root from the
statement after it, whether or not the statement stands: the modules a file
reaches are read from its syntax alone. A file belongs to the root whose
directory contains it, the deepest if several, and is one module by whichever
path it is reached; a file under no root is checked but cannot be reached. A
root that is not a directory, two roots with one name, one directory under
two names, a name under a root that is both a file and a folder, and a root
named as a `public` name bare in every file are LUS1013. Each is an error
of the roots, but a name that is both a file and a folder: only a path that
names it finds it, since the run reads no folder of a root that no path
reaches, and its error stands at that path
([What a run reports](errors.md#what-a-run-reports)).

`std.prelude` and `std.fixed_integers` are always in scope: their `public`
names are bare in every file, below the file's own names. The prelude has no
name bare in itself, and `fixed_integers` has the prelude's. A run with no
root `std`, or whose root lacks one of the two files, has no such names. A
name of the file, or one a pattern on a module binds, hides a name of the
prelude. The checker reads a definition of the library only through its role
([Roles](library.md#roles)): a name declared in another file is a name as any
other, and where the checker writes a role itself, as the `Equal` of a
hypothesis, it is the role's declaration, whatever the file binds that name
to.

A name no scope binds is LUS1004, with up to three close names. `self` outside
a `function`, and `Self` outside a `type`, are unknown there. So is a role
that a form of the language needs and that no declaration of the run plays:
the error names the form, as the `Unit` of a function with no `->`
([Roles](library.md#roles)).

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

A definition that binds a module, or a field of one, is written like any
other, in a file or a block, and `public` exports it. Where it has no declared
type and its value is nothing but a path that ends in a module, or in a name
of another module, its name is that module or that name itself: nothing new is
defined, and nothing unfolds. So a `public` definition whose value is a field
of another module is a re-export: the type stays that module's, opaque where
it is opaque.

**A pattern on a module.** A tuple pattern takes fields of a module by name,
in any order: `(Pointer, Access, allocate) = std.memory;`,
`(freeze = pin, leak) = std.memory;`. `name = other` binds `name` as
`other`. An entry is `name` or `name = other`, and any other pattern there is
LUS0005; a name it binds twice, or that the file defines, is LUS1007.
Fields not listed are not bound, which drops nothing. A name that is not a field is LUS2011, with the closest field;
one that is not `public` is LUS1005. At the top level, `public` before an
entry exports the name the file binds, and a tuple pattern whose value is no
module is LUS0005: "bind a module, or take the value apart inside a body".

**The graph.** A path whose head resolves to a root is an edge from the file to
the file it ends in. A module is loaded when first reached, and every module
that declares a role is in every run ([Roles](library.md#roles)). Modules that
reach one another are a cycle, LUS1003.

**Seeing and naming.** The checker sees every module in the graph. A value
whose type comes from a module the file does not reach is held, passed and
returned as any other; naming the type needs a path. A type is identified by
the file that defines it and its name.

A constructor written `.name` or `.(...)` needs nothing in scope; `Type.name`
and `Type.(...)` need the type or its former in scope
([Application](#application)) and the constructor exported by its module
(LUS1005, naming that module).

## Tuple types

A tuple type is a list of binders in parentheses, one at least. It is how a
function gives back several things, a value, a fact about it and a token:
`(got: T, same: Equal(.Initialized(got), content), access: Access(at, content,
part = part))`. A bare entry stands only in a result
([The result](#functions)).

- **Fields.** A later binder mentions an earlier one bare, and hides a name
  outside from that point on. There is no self name. Inside a type everything
  counts 0 (rule 1 of [Rules](theory.md#rules)).
- **Class.** A tuple type has the class its fields give
  ([Classes](theory.md#classes)), as a `type` with one constructor does, and
  never needs a tag. A mark at the head of a binder's type holds it at another
  class ([Where marks are written](theory.md#where-marks-are-written)): `made:
  tracked (at: Pointer(T), access: Access(at, .Uninitialized))`.
- **Values and patterns** take their entries as a call does, in the order of
  the fields, under their names where the tuple type is not `ghost`
  ([Application](#application), which refuses an entry with no name), and a
  pattern takes the fields as
  [`match`](#match) says; `_` ignores a field. A tuple value takes its type
  from the expected type where there is one, and a block with no value where
  a tuple type is expected is that tuple with every field found
  ([Blocks](#blocks)).
- **A default** on a field is the default of a parameter
  ([Application](#application)).
- **Equality is structural**: the same types in the same order, with the same
  marks, up to the names of the fields. A default is no part of the type.
- **Not a resource.** Anyone can build a tuple; a resource is a `type` with a
  private constructor ([Private constructors](tokens.md#private-constructors)).
- **One field.** `(x: T)` is not `T`; its layout is in
  [Layout](compilation.md#layout). `()` does not exist: a list of none is
  `Unit`.

**A tuple with no type to take**, at an exit of a loop or a binding with no
type, makes its own from its fields, each `name = e` or a bare local. A field's
type is the type of its value, marked `ghost` where the value is a local held
at `ghost` and the type does not already say so. A later field's type that
names a local held bare by an earlier field names that field: `(after = now,
access = a)` with `a: Access(room, now)` is `(after: ghost Array(u8, n),
access: Access(room, after))`. Where several earlier fields hold it bare, it
names the first that holds it at every exit: `(a = i, b = i, proof = h)` with
`h: i < n` is `(a: u64, b: u64, proof: a < n)`, and a program that wants
`Equal(b, a)` declares the type. A binding is one exit. Nothing is guessed:
where no field holds the local at every exit, where a later type names a value
held as another expression, or where a field is `_`, it is LUS2002 with the
type written out, to declare.

**A loop's type**, with no expected type, is made by the first exit whose type
names nothing bound inside the loop, its body's locals and its invariants; the
written variables are bound outside it ([`loop`](values.md#loop)). A local
with a value is that value in a type (rule 1 of
[Rules](theory.md#rules)), and names nothing. Every other
exit gives that type. When every exit names such a value, it is LUS2002 with
the type the first one makes, to declare.

**One entry.** A tuple pattern `(name)` or `(name = pattern)` binds that field
of a tuple of any length, the others left out ([`match`](#match)). With one
entry the name always names a field, never a position: a field that does not
exist is LUS2011. A tuple whose fields have no names, as the equality of two
types ([Conversion and equality](theory.md#conversion-and-equality)), is taken
by place. A tuple value of one entry is `(name = e)`, or `(name)` where
a tuple type with a field `name` is expected; any other `(e)` is refused by
the [Grammar](#grammar). A tuple type where a value is expected is LUS2023,
and a tuple value where a type is expected, `(u64, u64)`, is LUS2036.

A tuple pattern on a module takes names from it
([Modules and visibility](#modules-and-visibility)).

## References

- Pottier and Protzenko, *Programming with Permissions in Mezzo*, ICFP 2013.
  [Functions](#functions).
