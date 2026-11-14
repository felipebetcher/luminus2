# Cells and paths

**Addresses.** An address is a value of type `Pointer(T)`, the role
`Pointer` ([Roles](library.md)), a former of `memory.lus` that the checker and
the backend know:

```
public external Pointer: function (T: Type) -> free Type;
```

It is one word, of class `free` whatever `T` is. A `Pointer` of a some-type
points to the value, `Pointer(ArrayList(T = u64))`
([Some value of a type](syntax.md#application)).
A `Pointer` gives no right: a read or a write asks an access to its cell
(below). It is an allocation, which never shows in the source, and an offset.
Two cells with a size, of two allocations, are at two addresses. A cell of no
size is at any address, so what an access tells of its address (`bounded`,
`apart`, `expose`) asks `sized: 0 < size(T)`.

An address outlives its cell. Once the cell ends, no access is at the address,
and its number may be the number of a cell made since.

There is no `+` on a `Pointer`. With `a` the number of a `Pointer(T)`,
`0 < a` and `a + size(T) < 2^64`, of every `Pointer`, with or without an
access, and nothing tests it at run time; this is the niche of a `Pointer`
([Compilation](compilation.md)). A `Pointer` is made by these forms and no
other, and each keeps the bound:

- an allocation: of the heap, of static memory, of the frame, or a constant
  in read-only data. It never holds zero nor ends at `2^64`, and an
  `external` that gives a `Pointer` assumes it;
- `.pointer` of a place, and a field step, since a field lies inside its
  record;
- an index step, `index` and `slice`, which owe their bounds;
- `retype`, which owes that the new cell is no larger;
- `outer`, the record of a field address;
- a cast, which needs equal types;
- a view at the parameters an access states, which keeps the number;
- a read, which gives a `Pointer` made before;
- `from_exposed`, which gives the address of an access;
- `with_address`, which owes the bound;
- `from_bytes` of a proof of `Valid` at a `Pointer`, which owes the bound
  ([`Valid`](proofs.md#valid)).

`pack`, `unpack` and `to_bytes` make no `Pointer`. `at_cell` and `at_offset`
name an address at any number, but they are erased, so no `Pointer` that runs
comes from them.

**A cell and its content.** A **cell** is a place in memory that holds a `T`:
an allocation of `memory.lus`, a local
with an address (below), static memory ([Definitions](syntax.md#definitions)),
and each field or element of a record or array in a cell. Its **content** is a
value of `Content(T)`, the role `Content` ([Roles](library.md)), a type of the
prelude:

```
public Content = ghost type (T: Type) { public Uninitialized, public Initialized(value: T) };
```

A `T` where a `Content(T)` is expected is its `.Initialized`, and so is a
constructor of `T` or a call whose type only that place fixes, taken at `T`.
`.Uninitialized` stands in types, in `[.Uninitialized; n]` and for a field
written into a cell (below), never as a value in the program (LUS2024). A
content is **full** when it is `.Initialized(v)` and
no array in `v`, at any depth, has a cell that is not full; `Full` of the
prelude says so and the checker decides it
([Decided arithmetic](proofs.md#decided-arithmetic)).

**`Access`.** The right to use a cell is a token:

```
public external Access: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1) -> tracked Type;
```

`Access(at, content, part = p)` says what the cell holds and which part of the
right it is; part 1 is the **whole** access. A call need not name an access:
the search finds it by its address
([The search for tokens](tokens.md#the-search-for-tokens)).

A read and a write are calls of `memory.lus`, each one load or one store, and
what each asks and leaves is its type:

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

A read at a `free` type is `read`, at any other `move_out`. `part` of `read`
is fixed only by the access found, so a read takes all that is held and gives
it back. A cell ends at the end of the scope of its local (below) or at a
`deallocate` of `memory.lus`, and its end asks the whole access with a content
`.Uninitialized`, as a write does. Reading a content that is not full is
LUS4005; overwriting or ending a full content of class `linear` is LUS4006; no
access in scope is LUS4018; less than part 1 where part 1 is asked is LUS4019.
Each takes the access, so is no term, bound in front of its statement
([Blocks](syntax.md#blocks)). The equation `same` is taken apart where the
value is bound, so the value read is the content, by conversion: reading is
knowing. A type speaks of what a cell holds only through the content of its
access.

A cell has the one type of its `Pointer(T)`. A cell of a some-type
([Application](syntax.md#application)) takes any value of it, and the access
says which.

**Forgetting.** Where a cell is asked empty, by an access at
`.Uninitialized` or by an equation `content_at(cells, i) == .Uninitialized`,
and the content it holds is of class `free`, the content is forgotten first: a
change of the content, not an equation. It goes cell by cell: a record field
by field (a field used once must have been moved out), an array cell by cell,
or whole where its cells are not known one by one. So a write, a write at an
index and the end of a cell take a `free` content. When the search forgets is
[The search for tokens](tokens.md#the-search-for-tokens).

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
- `x[i]` and `x[i].pointer` owe `NaturalLess(natural(i), n)`
  ([Decided arithmetic](proofs.md#decided-arithmetic)).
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
  Only the end of the cell takes the mark: a value that holds one (a
  `Frame`, or a tuple with one in a field) stands only where its cell ends
  or where what made the cell is opened (LUS4031), so the mark never
  leaves the frame and each path ends the cell once.
- A read by name reads through the access, and `mutable x = e;` writes
  through it, by the rules of a cell.
- `x.pointer` is a `Pointer` of its type with the positional value parameters
  of a `type` left out, but one its layout reads
  ([Compilation](compilation.md)).
- In an erased position `x` is the content of its access (rule 1 of
  [Rules](theory.md#rules)).
- The cell ends at the `}` of its scope, before the value of the block is given
  or a jump of a loop leaves the scope ([`loop`](values.md#loop)), and its
  whole access must be there (LUS4019) with a content its end accepts
  (LUS4006). So an address may leave, but an access to it cannot: it is
  LUS4018.
- A loop whose body writes it carries its cell from turn to turn, full of the
  current value where it was full at the entry ([`loop`](values.md#loop)).

Any other local has no address; `mutable x = e;` rebinds it, and `x` takes
the type of the new value, whatever it is: a local with no address is a value,
with no cell to fit.

**Records.** For a type with one constructor and for a tuple, `v.field` names a
field, at any depth, where the constructor is visible
([Modules and visibility](syntax.md#modules-and-visibility)). A quotient has no
path ([`match`](syntax.md#match)); a value of several constructors is taken
apart by a binding or a `match`. On a some-type a path goes through to the
value, and names a parameter left out by its name. The type of a field stands
under the parameters and the fields before it, and never reads an index, so a
path gives no equation of an index: a binding or a `match` does.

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
application, or, under a cast, the field cast along it
([Conversion and equality](theory.md#conversion-and-equality)); it is stuck on
anything else. Eta holds for one constructor and no index. A lambda that
mentions `v.count` in a type captures that field, not `v`. A path is not a
pattern: a result for a path is bound first, then written.

**A record in a cell.** A record in a cell is its fields in cells: `p.f` is
the cell at the address of `p` plus the offset of `f`, and `p.f.pointer` its
address. An erased or `tracked` field has no cell: a path to it is a
projection of the content, never a load.

An access to a record whose constructor is visible is **cut** into an access
per field in the program, at the same part, and a **shell**; it is **mended**
from them. A field is reached by its name, so a constructor with no name is
cut and mended as a named one. The checker does both where a field or the whole
is asked ([The search for tokens](tokens.md#the-search-for-tokens)), so a field
is read or written while the others stand.

**The cells of the fields.** A field **mentions** a field, or a parameter of
its type left out, that occurs in its type after evaluation with definitions
folded, directly or through a field it mentions. The cell of a field that
mentions others has its type with those left out, a some-type
([Application](syntax.md#application)) whose erased fields are, in order, the
parameters left out, the fields mentioned, and the field itself as `self`. So
the cell of `buffer: Pointer(Array(T, natural(capacity)))` in an `ArrayList`
takes a buffer of any capacity, and the mend checks the fields against each
other. The cut of a cell of a some-type goes through to the fields of its
`self`.

**Views.** A field whose type mentions erased fields only is at the values
the access to the record, or the shell its cut left, states:
`Access(at, .Initialized(v))` gives the field's address and cell its type at
`v`'s values, and the shell keeps those values until the mend. The value of
a some-type is such a field, at the address of the cell. A view is valid
while an access states it: each use asks an access at its type, and once the
cells are mended into an empty cell at the some-type, a use of the viewed
address is LUS4018. A view costs nothing: the layout is the same at every
value of erased parameters ([Compilation](compilation.md)).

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
erased `.(T, token)`, `.Nil` by default. `kept` is `.None` by default,
or `.Some(n)` where a write started constructor `n` (from 0, so 0 for a
record) in an empty cell (below). Only the cut and the start make a shell, only
the mend takes one, and all three are built in.

**The cut.** It gives each field in order of declaration, then the shell. A
token that comes out of a cut is new: no shell names a token another cut gave
or the program made. What a cut gives is bound before it is taken apart
([Blocks](syntax.md#blocks)). A `tracked` field of the content comes out at the
cut: as itself at part 1; below it, only one of the tokens that have a part
(`Access`, `Allocation`, `Device`, `Stake`, `Seen`) or an allocator's
`A.Owned(instance, at, part)`
([Traits and instances](tokens.md#traits-and-instances)), at its part scaled by
`part_product(outer, inner)`. A content that holds another token is not cut
below 1 (LUS4019, "the content holds a `Prophecy`"); `Splits` says which types
split ([`Splits`](proofs.md#splits)). An empty access is cut into empty
accesses and no token, so a record is built in its cell field by field. Where
the constructor is not visible there is no cut (LUS4022).

**The mend** takes the shell, the access to each field and the `tracked` fields
that came out. A token answers for a `tracked` field by conversion, then by
[Decided equality](proofs.md#decided-equality)
([The search for tokens](tokens.md#the-search-for-tokens)), and holds what the
shell's content has there only if it is **the one the shell names** (its place
in `taken`), or if its **type is all there is of it**: `Access`, `Allocation`,
`Shell`, `Stake`, `Open` of `system.lus`, or a tuple of these, but not a type a
later instance fills in, as `A.Owned`. Any other token holds what it is. The
search offers the named token first. There are two mends:

1. Where each field holds what the content of the shell has, the mend gives
   that content back, at any part, and owes nothing more.
2. Otherwise it asks part 1 (LUS4019) and is a use of the whole: below part 1 a
   shared record is never changed, and a `tracked` field must be the one the
   shell names ("the shell of `p` gave out another `Answer` at `answer`"). It
   gives the content asked, compared field by field by conversion and then
   [Decided equality](proofs.md#decided-equality), or, if none is asked, the
   constructor applied to the fields as they are, with each `tracked` field
   that is the named token read from the shell's content. An erased field whose
   type has not changed is the shell's where nothing else fixes it or it is a
   proposition of the constructor; any other is found or decided at the new
   content ([Application](syntax.md#application)). The mend is checked in one
   go.

A known content asked says which mend is tried; otherwise the first is. A
content `.Initialized(v)` with an unknown in `v` is not known. When it is
the constructor written out with an unknown, the whole is asked, every field
is in the program and the first mend fails, the mend waits for the
statement that asks it, which fixes the erased fields the mend leaves open;
a mend at the end of a scope does not wait.

**An index.** A record whose one constructor refines an index is cut and mended
as any other. A content that is a variable nothing took apart is taken apart by
a pattern binding where unification defines it ([`match`](syntax.md#match)), so
the cells hold its variables and the binding gives the index equation;
elsewhere the cut projects. The second mend builds the constructor at the index
its fields fix. An index the cell's type leaves out is that one; any other that
does not convert with the cell's is an equation the mend owes, decided by
[Decided arithmetic](proofs.md#decided-arithmetic) and
[Decided equality](proofs.md#decided-equality) where the whole is asked, and
the content is cast along it
([Conversion and equality](theory.md#conversion-and-equality),
[Equal types](proofs.md#equal-types)); its failure is "`p` is asked whole, and
its constructor fixes another index than its cell has". Where the fields are
those of the shell's content, the checker proves it by cases, a `match` of one
case on that value.

```
Header = type { (length: u64, kind: u64) };

// header: Pointer(Header), with Access(header, .Uninitialized) in scope
mutable header.length = 0;             // cut: the cell of `length` is written, the shell stays in scope
mutable header.kind = 3;               // mended where asked: Access(header, .(length = 0, kind = 3))
```

A token inside a content is used by following its path: in `get` of
`array_list.lus`, `vector.buffer[index]` reads `buffer` through the access
`read`, and the element through `held.buffer_access`, which comes out at the
cut and goes back at the mend. A read of the whole moves the record out and
puts its tokens in scope; a write of the whole finds them back.

**A variant in a cell.** A value of a `type` of several constructors, none
refining an index, is a **variant**. In a cell it is its tag and the fields
of one constructor, at the offsets of [Compilation](compilation.md).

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
  (`m: Message = .Page(bytes = .Uninitialized);`) are started the same way,
  and a record whose constructor has no name by `.(...)`:
  `mutable header.dereference = .(length = 0, kind = .Uninitialized);`.
  An erased or `tracked` field given there has no cell: its value comes into
  scope with no name, and the mend offers it first for that field, checked
  against the fields as they are then. A cell of an array is started the same
  way, `mutable a[i] = .D(f = .Uninitialized);`: the access to the array is
  cut at that cell (below), and mended with `update(cells, i, c)` once that
  cell is mended.
- A `match` on the address reads the tag through `Shell(p, .Initialized(v))`,
  at any part, where no access at `p` is in scope and the known layout has
  the tag shape (tag bytes at offset 0 that no field covers) or no tag. With
  the niche shape, an unknown layout, or a shell whose content is not
  `.Initialized(v)`, it is LUS4018: "the shell `shell` holds no byte of the
  tag: `Slot` keeps its tag in a field; add `#[tagged(u8)]` to `Slot`"
  ([Definitions](syntax.md#definitions)).

**Arrays.** `Array(T, n)` is `n` values of `T` at consecutive addresses, a
former of the prelude the checker and the backend know:

```
public external Array: function (T: linear Type, n: Natural) -> linear Type;
```

It has the class of `T`, and `Array(T, 0)` is `free`. As a local, a field or a
tuple entry, `n` is a closed term (LUS6002, [Compilation](compilation.md));
behind a `Pointer` it may be anything. A local array is a local with an
address. Two array types are equal when
[Decided arithmetic](proofs.md#decided-arithmetic) decides their lengths equal
([Equal types](proofs.md#equal-types)). Its values are `[e; n]` and `[a, b, c]`
([Literals](values.md#literals)).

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
cell empty. A value in hand is a name held in the program and its fields in the
program; the result of a call that is no term; a call that is a term of a
callee that runs (in hand or a global name), whose result is held in the
program and whose arguments for binders in the program are in hand or integers;
a tuple or constructor whose fields in the program are in hand, integers or
functions; a name bound to one of these; a key
([Constants and keys](values.md#constants-and-keys)); and a local of a hole, as
it was at the site. A name held at `ghost`, a call of a `ghost` function,
`absurd` and `cast` are not in hand. A type names a value in hand by its name,
which stands for the list of its cells, all full, so it is `Filled`
([Decided arithmetic](proofs.md#decided-arithmetic)) and its bytes are full
([`Valid`](proofs.md#valid)). A literal named in a type is that list,
`contents([a, b, c])` or `[.Initialized(e); n]`, and so at every depth of a
value written out. A top-level constant is named by its name, unfolded only
where a step needs what it holds; a key is named by its name and not unfolded.
A cell behind an address is never in hand.

**The length of a content.** A binder for the content of an array is an erased
array, `cells: ghost Array(T, n)`, never a bare `List(Content(T))`. A list
given there owes that its length is `n`: the checker pairs it with a proof of
`Equal(length(list), n)`, erased and never written, which the kernel checks as
any decided proof. A term of type `Array(T, n)`, or a list whose length is `n`
by computation, needs none. Otherwise the length is a goal of
[Decided arithmetic](proofs.md#decided-arithmetic)
([Decided arithmetic](proofs.md#decided-arithmetic), "Contents"), read off the
form of the list by the prelude's lemmas: `.Nil`, `.Prepend`, `[e; k]`,
`append`, `take`, `drop`, `update`, `contents`, and a term of type
`Array(T, m)`; any other list is an atom, whose length a fact in scope gives
(LUS3001 where none does). In a type, the facts in scope are the binders before
it.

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
`cell_of_offset_range_is_shifted_cell`, proved; the checker states them where
it cuts, and [Decided equality](proofs.md#decided-equality) reads them.
`address_offset` gives the number of a range, `address(at) + i * size(T)`,
under `within: i + k <= n`; only a program calls it.

An access to an array is cut, where a range or a cell is asked
([The search for tokens](tokens.md#the-search-for-tokens)), into the accesses
to two ranges, and one cell is an access at `at_cell(at, i)`. The content of a
piece is spelled one way, with `cells` the content of the array:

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

**Layout.** `layout(T)` of the prelude is the layout of
[Compilation](compilation.md) as data:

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
[Rules](theory.md#rules)). The checker computes it in conversion:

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
| a tuple type, a `type` of one constructor | `.Record` of its fields, with the size and alignment of [Compilation](compilation.md) |
| a `type` of several constructors, decided as below | `.Tagged`, `.Niche`, `.Untagged`, or the `.Record` of the one built ([Compilation](compilation.md)) |

A record is laid out where the layout of each field is known whatever the
variables it names (so `ArrayList(T)` is laid out for every `T`); a field whose
layout reads a variable leaves it stuck. A type of several constructors is laid
out where three answers do not depend on its variables: whether it needs a tag
([No size](proofs.md#no-size), decided once at the declaration); the layout of
every field; and which constructor, if one, is built alone. A constructor is
not built where a field is of a `type` of no constructor; it is built where
each field's type has at its head a former whose constructors no variable
changes (a `type`, a declared type, an array, a function, a tuple type or a
sort; not a frame mark), or names only earlier fields; a field of a type
variable, an application of one, or a call stuck on a variable leaves it
waiting. Two built constructors decide that none is alone; fewer, with one
waiting, leave the type stuck. Indices are erased and read by no layout.
`layout` is stuck at a type variable, an integer of open sign or width, a stuck
field, `Text`, a declared type the table does not hold, and a type asked inside
its own layout.

`rep(value)` is a value seen through the layout of its type:

```
public Rep = function (layout: Layout) -> Type { .. };
public external rep: ghost function (T: Type = _, value: T) -> Rep(layout(T));
public rep_cells = function (T: Type = _, cells: List(Content(T))) -> List(Content(Rep(layout(T)))) { .. };
```

`Rep` of an array is the list of its cell contents; of a record, the chain of
its fields with bytes, `(head, tail)` to `Unit`; of several constructors,
`.Error` past each record before its own, then `.Ok` of its record, but the
last, which stands alone; of a scalar, `ScalarRep(kind)`, its bytes as a
`List(Byte)`, but an address, which is `(number: Natural, reach: Natural, word:
List(Byte))`. The checker computes `rep` where `layout` computes and the value
is a constructor (at an array, `rep_cells`; at `pack(x)`, `rep(x)`; an integer,
`bytes.fixed_integer_bytes`; a `Byte` `b`, `[b]`; an address,
`bytes.address_rep`, whose word is its eight `bytes.piece`s); it is stuck at a
`Thread`, a function, and an integer or address where `bytes.lus` is not
loaded. No function goes back from a view: bytes are read as a value by a proof
of `Valid` ([`Valid`](proofs.md#valid)).

**Size and alignment.** `size(T)`, padding included, and `align(T)` of
`memory.lus` are `size_of(layout(T))` and `align_of(layout(T))`, which read the
numbers of a layout (an array's size is `count` times its element's; an
`.Unaligned` has alignment 1). They compute where the layout does, in
conversion and in [Decided arithmetic](proofs.md#decided-arithmetic), and are
stuck, an atom to [Decided arithmetic](proofs.md#decided-arithmetic), where it
is stuck: `Array(Byte, size(u64))` and `Array(Byte, 8)` are one type.
`size(Array(T, n))` is above zero exactly when `n` and `size(T)` are, which
[Decided arithmetic](proofs.md#decided-arithmetic) knows for open `T` and `n`.
The backend lays out types by its own code, and refuses to build where it
differs from a `layout` that computes: that is LUS9003, a defect of the
compiler.

**Floats.** `f32` and `f64` are IEEE-754 binary32 and binary64, C's `float` and
`double` ([Compilation](compilation.md)), one declared former of `floats.lus`,
of class `free`, reached as `std.floats`:

```
public Precision = ghost type { public Single, public Double };
public external Float: function (precision: Precision) -> free Type;
public f32 = Float(.Single);
public f64 = Float(.Double);
```

A float is its bits: `bits_of(x)`, erased, the `Natural` they spell. A float
literal is `from_bits` of its bits, a value form
([Literals](values.md#literals),
[Constants and keys](values.md#constants-and-keys)). The bits are the sign,
`exponent_bits` (8 or 11) and `fraction_bits` (23 or 52). `floats.lus` defines
over bits `b` at precision `p`: `sign_place(p)`, `sign_bit`, `unsigned_bits`,
`exponent_field`, `fraction_field`, and `class_of`, which is `.Nan` or
`.Infinite` for an exponent of all ones (fraction nonzero or zero),
`.Subnormal` or `.Zero` for an exponent of zero, and `.Normal` otherwise. Each
operation is an external, one instruction, with the precision a key found from
an operand; `b(x)` is `bits_of(x)`:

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

A vector is `count(lanes)` integers, lane 0 at the lowest address, aligned to
the lesser of its size and 16 bytes ([Compilation](compilation.md)).
`lane(v, i)`, erased, is `pattern` of lane `i`, 0 past the last; lanes
determine the vector (`vector_injective`), and `vector_bits` reads them as one
number. Where a vector is expected, a list literal of exactly `count(lanes)`
items of the lane type builds one (another count is LUS2001; `[e; n]` builds
none): it is `splat` of item 0 then `insert` of each next item in order,
running as those calls do; it is a value form where all items are literals, and
the checker computes it to one where all are closed
([Constants and keys](values.md#constants-and-keys)). `lane` computes on
`splat` and `insert` at a closed index below the count.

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

`.Whole(n)` is `n + 1` and `.Fraction(w, rest)` is `w + 1/rest`; `.Last(n)` is
`n + 2` and `.More(n, rest)` is `n + 1 + 1/rest`. The constructors are not
exported. Where a `Part` is expected a number is that part, and `3/4` is the
exact quotient `3 / 4` of two parts; a `Natural` becomes one by `part(n)`.
Each stands in types. `part_sum`, `part_quotient`, `part_half`,
`part_product(outer, inner)` (the part of a token held in a content whose
access has part `outer`), `PartLessOrEqual` and `PartLess` are definitions over
`part_top` and `part_bottom` in lowest terms, decided by
[Decided arithmetic](proofs.md#decided-arithmetic). Any part reads; part 1
writes, moves out and ends a cell. How parts are split and joined is
[The search for tokens](tokens.md#the-search-for-tokens).

**Rationals.** `Rational` of `rationals.lus` (`std.rationals`), of class
`ghost`, is data, so equal rationals are one value:

```
public Rational = ghost type { public Zero, public Positive(part: Part), public Negative(part: Part) };
```

`.NonNegative(n)` is a natural as an integer, and `rational_of_integer` an
integer as a rational. The functions read a rational as `rational_top(x)` over
`rational_bottom(x)` in lowest terms and give their result by
`rational_fraction`: `rational_sum`, `rational_difference`, `rational_product`,
`rational_negation`, `rational_absolute`, `rational_inverse` and
`rational_quotient` (both `0` at a zero divisor), and the orders
`RationalLessOrEqual` and `RationalLess`.
[Decided arithmetic](proofs.md#decided-arithmetic) decides what is linear over
rationals; `rationals.lus` proves the field and order laws for the rest.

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
allocation; no access is at the result unless a law says which address it is.
`expose` takes a token, being no function of its argument (rule 6 of
[Rules](theory.md#rules)), and only a cell with a size is exposed.
`from_exposed` is the only way from a number to an address: the access proves
the cell is still there, and so the only one at that number. `==` on addresses
compares numbers ([Operators](values.md#operators)). `with_address_same` (an
address moved to its own number is itself) and `with_address_twice` (two moves
are the second) are declared, each taking the premises of its moves, and
`moving_back_to_own_number_restores_address` is proved from them. Since
`placed` ([The search for tokens](tokens.md#the-search-for-tokens)) gives an
access's address its alignment, `Aligned(T, at)` lets
[Decided arithmetic](proofs.md#decided-arithmetic) decide that the low bits of
its number are zero: `tagged.lus` keeps a bit there by `+`, `%`, `-` and
`with_address`, and [Decided arithmetic](proofs.md#decided-arithmetic) decides
`fits`.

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
  (`length_of_bytes_is_size`). `content_bytes(content)` is that of a content,
  an erased `Array(Byte, size(T))`. `from_bytes(valid)`, erased, is the value a
  proof `valid: Valid(T, bytes)` holds ([`Valid`](proofs.md#valid)), with
  `bytes` implicit; `from_to_bytes` says it undoes `to_bytes` of a filled
  value.
- `bytes_of(at)` is `retype` of `at` to `Array(Byte, size(T))`; the access to a
  cell is an access there with content `content_bytes` of its content, an
  `Access` like any other
  ([The search for tokens](tokens.md#the-search-for-tokens)). `value_at(raw)`
  is `retype` back to `T`; an access at `raw` with content `bytes` is an access
  to a cell of `T` with content `from_bytes(valid)` where `Valid(T, bytes)`,
  `Aligned(T, raw)` and `Kept(T, bytes, part)` hold; all-`.Uninitialized` bytes
  are an empty cell and owe no `Valid`. The two undo each other, and the
  checker goes between them where bytes or the value are asked.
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

**What is built in.** Two forms of memory are built into the checker
([Principle](README.md#principle)): the address of a field, and the cut of an
access by field, with its shell and mend. `Pointer` and `Array` name them, and
a new record adds no `external`. The cell of a local with an address is the
checker's call of `cell` and `end_cell` of `memory.lus`, which are not public,
with the rule of its mark above. `Access`, `Shell` and `Frame` are `tracked` by
their type ([Where marks are written](theory.md#where-marks-are-written)).
Everything else of this section is an `external` of the library.

## References

- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost
  Types*, OOPSLA 2023. `Access`.
- Xi, ATS. Views, and arrays as iterated separating conjunction.
- Boyland, *Checking Interference with Fractional Permissions*, SAS 2003.
  Parts of an access.
