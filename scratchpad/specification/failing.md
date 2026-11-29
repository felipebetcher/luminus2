# Failing programs

Each entry: the program, the passage of `language/`, the verdict it gives,
what the compiler says, and where the defect is judged to be.

## The checker

- `propositions/under_parameters.lus`, `not_flips`. theory.md, Rules 4 (a
  function type to a proposition is a proposition) and syntax.md, The top
  level (only a definition of class `free` is computed): the definition is
  erased, the hole is decided under its parameters (proofs.md, Under
  parameters) and fails at `a = 1, b = 0`: LUS3001. The compiler computes
  it as a `constant` and says LUS2029. Defect: `luminus_checker`, the top
  level computes a definition whose class is `ghost`.
- `traits/errors.lus`, `smallest`. errors.md, What a run reports (the
  binders of a call are checked in the order of the declaration; one whose
  type reads a binder that failed is not): `T = Natural` fails its sort
  `free Type` (LUS2019), and `decidable_order`, which reads `T`, is not
  asked. The compiler says LUS2002 for `decidable_order` and nothing of
  `T`. Defect: `luminus_checker`, the class of a binder found is asked
  after the instances of later binders, and a failed binder does not stop
  what reads it.

## The parser

- `syntax/messages/found_and_expected.lus`, line 3, `b2: function () ->
  ();`. syntax.md, Grammar, A result (one entry at least; `()` does not
  exist): LUS0001. The parser accepts `-> ()`. Defect: `luminus_syntax`.

## Codes the text gives no condition for

The coverage test fails on each (a code of the table no program expects).

- LUS6011 and LUS6014: compilation.md, Declared functions, says a function
  value crosses as a C function pointer and a declared function used as a
  value is the lambda that calls it, so both programs are accepted
  (`externals/c_crossing.lus`, `sorted` and `applied`, pass). Nothing
  gives either code. Defect: `luminus_diagnostics`, two rows to delete.
- LUS9005: errors.md, Limits: every budget passed, the evaluation of a
  `constant` among them, is LUS9002. Nothing gives LUS9005. Defect:
  `luminus_diagnostics`, a row to delete.
- LUS4031: memory.md, A local with an address: the frame mark is made and
  taken by the checker alone, and no program can name or take it, so no
  program can break the rule; a breach is a fault of the compiler
  (LUS9003). Given by `luminus_typing` (`typed.rs`, `take_place_frame`)
  through `luminus_checker` (`usage.rs`). Defect: those two and
  `luminus_diagnostics`, the code to delete and the guard to be a fault.
- LUS2016 for "no statement stands here to bind it in front"
  (`luminus_checker`: `operators.rs`, `places.rs`, `records.rs`,
  `cells.rs`): values.md no longer names such a position, since every
  expression that runs is in a statement (Hoisting). No program reaching
  it was found. Defect, if one is: `luminus_checker`.
