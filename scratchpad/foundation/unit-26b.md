# Unit 26b: one value, stated by instance

## What is asked

`language/theory.md`, What a type is made of: whether a type has one value
is `OneValue` of the prelude, which a declared former has where it states an
instance; the mend reads it (`language/tokens.md`, The moves). Rows a5.14
and a4.28.

## What exists, on this branch

- The class (`class.rs`): `TypeClass::token`, set by `is_token_former` for
  every `tracked` external with no `tracked Type` binder, and read through
  `TypeClass::single` by conversion (`convert.rs`, `single`,
  `single_type`, `skipped_positions`), the cut (`cells.rs`, `Piece::Token`)
  and the elaborator (`rows.rs`).
- The walk `OneValue` (`convert.rs`), a property of the one driver
  (`walk.rs`), whose leaf at a declared former is that class.
- The judgments (`judgment.rs`, `Judging`): one property for every
  judgment, the table of instances read at a declared former
  (`instance_premises`, `Stating::Instance`), facts as data.

## The design

`OneValue` becomes a judgment (`luminus_terms::Judgment::OneValue`), a
role of the prelude (`#[role(OneValue)] external OneValue: function (T:
Type) -> ghost Type`), and one more judgment of `Judging`. Its rules at
each shape are those the walk of `convert.rs` had: a proposition holds;
a sort fails; a function type holds where its result does (eta); a tuple
type and a record (one constructor, no index) where each field does,
whatever its mark; another `type` fails, and one met again inside its own
fields fails; a `match` that waits where each branch does; a variable by
its sort `proposition` or by a fact; a declared former of class
`proposition` holds, and any other only by its instance and premises.

Then the class keeps no `token`, `is_token_former` goes, and the walk of
`convert.rs` goes: conversion asks the walk of the judgment with no facts
and premises that fail (`Check::one_value_type`), and every reader of
"single" (conversion's shortcut, the arguments it skips, the cut and the
mend, `rows.rs`) asks that. One walk, one place.

Conversion reads no fact in scope. A hypothesis `OneValue(T)` makes a
decided hole hold, never two values convert: conversion that reads local
hypotheses is equality reflection, and under a false one `0` would be
`1`. The kernel's answer for a type with no fact is kept in the memo of
the walk; a walk with facts keeps nothing, as now.

## What the sources do, and what differs

- Lean 4: `isDefEqUnitLike` (Meta and kernel `type_checker.cpp`), a
  structure of one constructor and no field is one value; proof
  irrelevance by the sort `Prop` of the type (`is_def_eq_proof_irrel`).
  Structural, never by a hypothesis; an `axiom` type is never unit-like.
- Agda: eta for records and `isSingletonRecord` (`TypeChecking/Records`),
  a record each of whose fields is a singleton, read in conversion and to
  solve metas. A postulate is never a singleton.
- Rocq: `SProp`, definitional irrelevance by the sort; an `Axiom` declared
  in `SProp` is irrelevant by its declaration alone.
- Iris: `Timeless` and agreement are classes per primitive, apart from
  `Fractional`.

Taken: structure decides for what has structure, and an opaque former
only by what it declares, never by a fact in scope. Different: the
declaration is an instance, a value of a judgment, not a sort, so it may
have premises (`OneValue(Box(T))` from `OneValue(T)`), which Rocq's sort
cannot say. Cost: one visit of each part, kept by the type with no facts;
a former's instance is a lookup.

## The model

The model reads a token former in a content as `token P p` or
`whole_token P`, whose carrier is `unit`: `token_one_value` and
`whole_token_one_value` (`builtin.v`) prove one value of every such
reading. So each instance the library adds has its row in
`model/README.md` proved by those lemmas at the former's reading, none
owed. A program's own former is an `external`, an assumption already; its
instance is assumed as every `external` is (`language/theory.md`). No
definition can prove it: the former is opaque.

## The accepted set

A `tracked` external with no instance is no longer one value: two tokens
of its type do not convert, the mend does not take one it does not name.
The library states the instance at each former that relies on it.

## Rows

- a5.14: `tests/traits/one_value.lus`, a former with an instance and one
  without, each converted and mended.
- a4.28: the mend over `Shell`, `Opened` and `Stake`, in
  `tests/memory/mend_named.lus` and a program beside it.

## Moved

Nothing; no row needs a later unit.

## Status

Building.
