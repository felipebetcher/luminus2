# Unit 3: the walk of a type, and polarity

Branch `unit/3-8f9qnd`. The plan of the unit while it runs.

## What the literature does

An inductive type may stand in an argument of another former. Three
proof assistants answer that question in three ways.

- **Rocq** (`kernel/indtypes.ml`, `check_positivity_nested`). It unfolds a
  defined function with `whd_all`. It accepts a nested inductive by
  checking the outer type's constructors again at the argument. Any other
  head refuses, and that includes an axiom. The one exception is the
  primitive array (`is_primitive_positive_container`), a container the
  kernel trusts to be positive. Rocq has no polarity declaration.
  `#[bypass_check(positivity)]` turns the check off.
- **Lean 4** (`src/kernel/inductive.cpp`). It also unfolds with `whnf`.
  A nested inductive becomes an auxiliary mutual block, and the block is
  checked as a whole. An axiom or an opaque constant gives "non valid
  occurrence". Lean has no polarity declaration.
- **Agda** (`TypeChecking/Positivity.hs`, `Positivity/Occurrence.hs`). It
  builds a graph of occurrences over every definition. The graph is
  valued in a lattice: `Mixed <= JustPos <= StrictPos <= GuardPos <=
  Unused` and `Mixed <= JustNeg <= Unused`. A data type's own occurrence
  must be `StrictPos` or above, so non-strict positivity is refused too.
  A postulate with no pragma is `Mixed` in every argument.
  `{-# POLARITY F ++ - _ #-}` states its polarities. The pragma is
  trusted and not allowed under `--safe`. Agda 2.8 adds `@++` on binders,
  checked against a body where there is one.

Rocq and Lean have no trusted boundary for formers. Their positivity is
the kernel's own check, and an axiom has no body to check, so it is
positive in nothing. Agda has postulates, so it needs a declaration that
is trusted beside them. Luminus is in Agda's position: an `external` is
the trust boundary, and its polarity is part of its assumption. So
decision 1.2 takes Agda's design:

- what a former states is trusted;
- a binder the former does not name is mixed;
- a `type` and a definition are summarised by parameter, as
  `syntax.md` states and `positive.rs` already does.

The array of Rocq is our `Array(T, n)` declared `strict`.

**One precision the text needs.** Our `positive` is "as the result of a
function type", which is Agda's `++` (strictly positive). It is not
Agda's `+`. A former that holds `T` under two arrows, as `(T -> R) ->
R`, is not strictly positive and must not be declared `positive`.
`theory.md` will say so, with the reason. No sort is impredicative, so
Coquand and Paulin's proof of `False` does not apply as it is written.
But no consistency result for non-strict positivity with large
elimination is one the kernel can rest on, so strict positivity stays.

**`strict` and `positive`.** Both let `Self` stand. They differ for every
other property:

- `strict` is entered as a field: the class, the judgments and "holds a
  code address" read it;
- `positive` is read as a function type reads its result.

Agda uses polarity only for positivity and subtyping, so it has no such
split.

## Every former a program can declare

- **An `external` giving a sort.** Each binder whose type is a sort,
  marked or not, takes `strict`, `positive`, `negative` or `unused`.
  Unnamed, it is mixed: `Self` there is LUS5004.
- **A binder of an `external` that is no sort.** This covers a value
  binder (`n: Natural`) and a binder of a higher kind (`F: function (T:
  Type) -> Type`). It cannot be named, and an argument there holds no
  occurrence. For example `Fix(function (T) { Self })` and `Index(f(Self))`
  are both refused.
- **A curried `external`** (`-> function (...) -> Type`). Its binders are
  counted along the whole spine of the rigid value.
- **A `type`.** It is summarised by parameter, as the greatest set read
  only positively. That is `positive.rs` as it stands.
- **A definition that computes a type.** It is unfolded. Inside its own
  opening it is summarised by parameter.
- **A variable, a field of a record or a projection applied.** For
  example `F(Self)` with `F` a binder, or `c.F(Self)`. It says nothing,
  so it is refused.
- **A `match` that waits.** It is read by branch, under the conditions of
  `syntax.md`.
- **The judgments' own formers** (`Splits`, `Objective`, `Capturable`,
  `NoMask`). They state nothing, so they are mixed by the general rule.
  `Known::reads_a_property` goes.

## Order of work

Each step is a commit that passes `check.sh`. Step 1 can land alone.

### Step 1. Polarity, end to end

This closes the soundness hole.

- **`luminus_terms`.** A `Polarity` enum: `Strict`, `Positive`,
  `Negative`, `Unused`, `Mixed`. `Declaration::External` gains its
  polarities by binder, held in the block beside the declaration, so the
  count has no limit.
- **Elaborator.** `attributes.rs` hands the binders it names to the
  external's declaration, and the attribute is read.
- **Kernel.**
  - `positive.rs`, `strictly_applied`, reads the polarity of each argument:
    - `strict` and `positive` are read on;
    - `unused` holds anything;
    - `negative` and mixed hold no occurrence.
  - A `type`'s parameter that passes through a declared former follows the
    same rule.
  - `reads_a_property` goes.
- **Library and `tests/std`.** Each former the library's own types need,
  and no more, since each is an assumption:
  - `Pointer(T = unused)`;
  - `Array(T = strict)`;
  - `Trade(Give = negative, Get = positive)`.

  Then each type of the library that puts `Self` in another declared
  former is read: `Access`, `Shell`, `At`, `Unaligned`, `Thread`,
  `Prophecy`, `Own` and `Invariant`. A former gets a polarity only where
  a type needs one; the others stay mixed. The plan names `Box`, `Give`
  and a wand, but none of them is a former in `library/`.
- **Tests and rows.**
  - `tests/inductive/` gets these programs:
    - `a1/p2/positivity_undeclared.lus` (a1.37, the a1 1 defect);
    - `a1/p2/attribute_polarity.lus` (a1.17), its positivity half;
    - `a7/m2/polarity.lus` and `positivity_declared.lus` (a7.7, the a7 1
      defect);
    - `a1/p/r/positivity_declared.lus`, the proof of `Empty`, now
      LUS5004.
  - New probes cover every declared shape listed above.

### Step 2. A field held `tracked` over a `ghost type`

This closes a7.9, a1.36 and the a7 3 defect.

- **The rule.** Under a `tracked` holding, a field mark or a binder, a
  `type` that states `ghost` is read by its fields. Its fields' answer to
  "used once" decides the class.
- **Where.** `TypeClass::marked` today gives `ghost` from the stated
  class alone. Step 3 moves it onto the walk, as a leaf of the class
  that depends on the holding.
- **Programs.**
  - `a7/m2/tracked_ghost_field.lus`;
  - `a1/p2/tracked_ghost_list.lus`;
  - `library/programs/tracked_list_fields.lus`, which #965 cites. It is
    not on `main`, so the program goes in from #965's text if the
    coordinator has it, and is written from linked_list 238, 253 and 372
    otherwise.

### Step 3. One decomposition and one driver

This is `s1 f1` and closes a7.6.

**The decomposition.** It is a new module, `rules/walk.rs`. It gives the
parts of a type at its weak head, one at a time, each with the polarity
it stands at. The polarity is the vocabulary of positions:

- a field is `Strict`;
- the result of a function type is `Positive`;
- a binder of a function type is `Negative`;
- an argument of a declared former is what the former states;
- an index, an argument the former does not name and an argument under
  a variable head are `Mixed`.

Its heads are these:

- a sort;
- a function type with its kind, and a row type;
- a tuple type with the marks of its fields;
- a `type` at its arguments, whose parts are the fields of each
  constructor under new variables;
- a declared former;
- a `match` that waits, whose parts are its branches;
- a value that waits, with the class its sort selects.

A property says which polarities it enters and what it answers at a leaf.

**The driver.**

- **Memo.** One memo of the region, keyed by the property and the type
  value, with the refinement floor `classes` and `codes` have now.
- **Stack.** One stack of the formers and `match`es met.
- **Cycles.** Each property says whether its cycle reads as least or
  greatest. One rule covers a type met again:
  - at arguments that convert, it gives the assumption;
  - at other arguments, it gives the assumption where each argument that
    differs is a type with the same final answer of this property;
  - otherwise it is read again within the bounds, and refused with
    `Bound` beyond them.
- **Why the second clause holds.** It generalises the class's `Nest(T)`
  key (`theory.md`, The class). No rule takes a type apart, so a field
  reads a type argument only through the walk of that same property.
  Today each walk has its own cycle rule:
  - the judgments assume "holds" at other arguments that have the
    property;
  - `holds_code` assumes "holds one" at any other arguments.

  The general rule is never less precise than these.
- **Provisional answers.** An answer is not kept when it leaned on an
  assumption further out. This is rustc's search graph, and the
  `class_met_again` and `leaned` of today. Neither is an answer kept
  when it read a `type` of the block in work that lacks constructors.
  That is `class_unwhole`, made general. Today `holds_code` keeps such an
  answer, which is a latent defect.

**The properties that move onto the driver:**

- **The class** (`class.rs`). It enters `Strict`. A function type is a
  leaf by its kind, and step 2's rule is its leaf under `tracked`.
- **`holds_code`** (`action.rs`). It enters `Strict`, except fields marked
  `ghost`. Today it never enters a declared former, so `Array(function
  ..., n)` says it holds no code address. Through `Array(T = strict)`
  the walk finds one.
- **`Objective`, `Splits`, `Capturable` and the reach of `depth`**
  (`judgment.rs`). They enter `Strict`. The reach also enters the parts
  of an erased function type. The facts stay the run's, asked at each
  part first.
- **`holds_frame`** (`known.rs`). It enters `Strict`, and so also enters
  fields of a `type`.
- **Positivity** (`positive.rs`). It is the property "where the sought
  stands". The sought is a type of the block or a parameter. Its answer
  is in the polarity lattice, composed along the path and met across
  siblings, and it stands where the answer is `Strict`, `Positive` or
  `Unused`.
  - It enters every polarity. At `Negative` and `Mixed` it reads the part
    as a value, as `occurs` does.
  - Its leaves are the per-parameter summaries of a `type` and of a
    definition in its own opening. Those summaries are found by the same
    driver at variables.
  - Its `opened` and `matches` stacks and its `assumed` and `leaned` state
    become the driver's.

**What only uses the decomposition.** Some properties build a value
rather than answer, so they keep their own algebra:

- **The one value.**
  - `has_one_value` (`convert.rs`) and `one_value_inside` (`typing.rs`)
    become one walk. "Has one value" is a property of the driver, which
    conversion reads.
  - The value is built only for a run that writes. The elaborator's
    `valid.rs` is the one caller, so it is built in `writer/`. There a
    function type into a type of one value is written as the function
    of its binders giving that value. Both readings then say "one value"
    for it, which is eta.
  - `class.rs:1066` reads the property.
- **The layout** (`layout.rs`). Its walk reads the parts of the
  decomposition. It stays stuck at a type that holds itself where no
  address stands between.

**What I keep apart, and why.** `needs_tag` (`matching.rs`) is no walk of
the parts of a type. It unifies the constructors of one former in pairs.
Its memo is keyed by the former and holds for the whole check. A memo
keyed by type value is cut at each refinement. So `tags` stays its own
memo, and `classes` and `codes` become the one memo of the walk.

**What goes:**

- the flags of `Check`: `classes_inside`, `class_met_again`,
  `class_of_argument`, `class_unwhole` and `codes_inside`;
- `class_least`, which becomes a setting of the class property;
- the three cycle rules;
- `Inside`.

**Documents.**

- The top of `walk.rs` states the algorithm, its cost and the sources:
  rustc's `structural_traits.rs` and its search graph, and Agda's
  occurrences.
- The kernel's `CLAUDE.md` replaces its paragraphs on `class.rs`,
  `judgment.rs` and `positive.rs`.
- `theory.md`, What a type is made of, gets the cycle rule as built and
  the precision on `positive`.

## Model

No `external` is added. Step 1 changes the signature of `Pointer`,
`Array` and `Trade`, so each row in `model/README.md` says that the
polarity is assumed and not proved. The model gives no meaning to a
`type`, so it has no statement a polarity could be checked against.

If the coordinator wants polarity proved, the lemmas are of monotonicity
on the interpretation:

- `Trade`'s `Give -∗ Get` is antitone in `Give` and monotone in `Get`;
- `Pointer`'s set depends on `T` only through `ty_size T`, which is fixed
  before any fixed point.

Those lemmas would be proved on the Mac. I do not think they are owed for
this unit.

## Risks

- **Nested types.** Moving the class onto the general cycle rule may
  change answers for nested types, `Nest(T)`. The tests of
  `tests/usage/` and `tests/judgments/` will show where.
- **Unit 8.** It lands entries in the order of the declaration. The
  programs written here use that order, and they are rebased as it
  lands.
- **The `free` or `linear` former.** `theory.md` says a former of class
  `free` or `linear` gives data, so `Objective` and `Splits` hold of it as
  of the arguments the walk enters. That is the walk's leaf for a
  declared former, so I build it in step 3, entering `strict` arguments.
  `#[property]`, `#[reaches]` and the removal of `judged_former` stay
  with unit 19.

## Size

- Step 1: about 500 lines.
- Step 2: about 200 lines.
- Step 3: about 600 new lines in `walk.rs`, and some 1,500 fewer across
  the walks it replaces.

This is the plan's L.
