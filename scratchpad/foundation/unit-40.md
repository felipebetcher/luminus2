# Unit 40, functions and lambdas: the plan

What the rows say today, on `1aaf5342`:

- a1.3, a2.1 (`function () { }`, nothing expected): LUS2002. The parser
  reads it as a lambda, and a lambda with nothing expected is refused.
- a2.2 (no `->`, the kind expected): LUS2001. `check_form` takes the kind
  expected only of a function that writes `->`.
- a2.3 (a key in a lambda): LUS4004. The replay calls every use of a
  local in the program from inside a lambda a capture, a key too.
- a2.4 (a tracked lambda): LUS4018 and LUS4021. The cause is in the
  kernel's count: a tracked function type is of class `ghost`, so a
  tracked function given to a binder stands in an erased position, and
  nothing of its body is counted (`count.rs`, `enter_held` raises
  `erased`). A tracked lambda that drops a token is then refused only by
  accident. A local bound first and passed by name is counted.
- a2.5, a5.31 (`Kept` left out): the same defect, then no environment.
- `lambda_binder_from_token`: LUS2002 for `P`, which the search of the
  statement fixes after the lambda is walked.
- `tracked_lambda_match_on_indexed`: passes; it goes into `tests/`.

## Mechanisms stood on

- The rule of a function and its driver (`luminus_kernel` `binders.rs`,
  `functions::driven`); the lambda (`functions.rs`, `lambda`).
- The count's lambdas and captures (`count.rs`, `Lambda`,
  `Check::captured`, `replay/captured.rs`), the replay's frames
  (`replay.rs`, `Event::Function`) and the capture of a use
  (`replay/uses.rs`).
- A walk that waits on an unknown of the type expected (`expression.rs`,
  `check_form`, `postpone`) and the stages at the end of a statement
  (`unify.rs`).
- A statement reserved in front and its part walked later
  (`Check::reserve`, `settle_reserved`, `Check::later`, `resume_*`).
- The search for tokens and its account (`tokens/`), which answers a
  tuple type field by field.
- Lambda lifting of a local function (`local.rs`, `over_locals`), and
  the kernel's abstraction of a value over distinct locals
  (`quote_over_spine`).

## Mechanisms added, and the shape others call them by

1. **A tracked function's body is counted wherever it stands.** A tracked
   function emits no code, so its type is `ghost`; yet a value of it is
   called where code runs and moves tokens. So the position around it
   does not erase its body: `function_begins` opens a tracked function
   with no erased position around, as a lambda opens with no type
   position, and the replay counts its body as tracked. One rule in
   `count.rs` and `replay.rs`.
2. **`function () { body }` with nothing expected** is the lambda at
   `function () -> Unit` that runs (`expression.rs`, the infer of a
   lambda). **A function with no `->`** takes the kind expected, as one
   with `->` does (`check_form`, `lifted_function`).
3. **A key is no capture**: the replay's capture reads `is_constant`.
4. **The environment of a lambda** (1.15). Shape others call: a callee
   declares `Kept: tracked Type = _`, `kept: Kept = _`, and a function
   binder one of whose binders is of type `Kept`. No name is read. The
   rule in the elaborator: a lambda whose type expected has a binder of
   a type that is an unknown sort, left open once every other stage of
   the statement ran, is walked with that binder as its environment.
   Inside it, the first use of a token of the scope around (by name or
   by the search) binds, in front of the statement of the body in work,
   a name reserved for it, whose part is walked once the body ends:
   the field of the environment binder. The token of the scope is no
   candidate after that. At the end of the body the type is solved to
   the tuple of those tokens in the order of first use, and each
   reserved part is walked. The result of the lambda, where it is that
   type, is found where its body ends as any tracked tuple. The
   callee's `kept = _` is then found by the search, field by field.
   So the term is closure conversion with an explicit environment, as
   rustc's upvar tuple is: an inference variable filled once the body
   is read, in order of first mention, read through the environment
   parameter. The kernel judges it as any term: no capture of a token,
   the count of the environment binder by its fields. Units 41 and 44
   call it by declaring that shape (`spawn`, 44); it is written at the
   top of `functions.rs` and in the elaborator's `CLAUDE.md`.
   Where `Kept` is given, the fields of `kept` are tokens in scope and
   the search reads them as any path; nothing more.
5. **A lambda waits for what its statement fixes**: a lambda whose type
   expected waits on an unknown waits until the stages of the statement
   ran (the search fixes `P` in `lambda_binder_from_token`), and only
   an unknown nothing else fixes becomes an environment.
6. **A local function's signature is read once** (from 9b): read in
   place; where the kernel says it chooses at compile time, the member's
   declared type is that signature abstracted over the locals it closes
   over (the kernel's `quote_over_spine`), so no attempt reads it first
   and a binder whose type holds a block is lifted too. What refuses a
   third reading: the attempt and `holds_a_block` go.
7. **Does this binder run** (structure 2; the elaborator's binder in a
   constant; a name added for a value given back). One question: a
   binder runs, and owes a layout, exactly where its value is in the
   program. A function written inside a constant standing that is not
   its whole value is run by the checker, as one of result `constant U`
   is; it is code only where the value the checker computes holds it,
   and what code owes of it is asked there. A binder the elaborator
   adds is a binder as any other, judged by where its value goes. This
   is a rule of the language: it goes into `language/values.md`
   (Constants and keys) with its argument. Zig analyses a function body
   only where a runtime reference reaches it; rustc's collector walks a
   constant's final value, not its MIR (`collect_const_value`).

## Research

Read through an agent, from sources: rustc `upvar.rs`, `closure.rs`,
`insert_upvar_arg`; GHC `Stg/FVs.hs`, `StgToCmm/Bind.hs`, Core Lint;
OCaml `closure.ml`, flambda `closure_conversion.ml`; Idris 2
`LinearCheck.idr`; Linear Haskell §3; Granule §2.3; Zig `Zcu.zig`,
`Sema.zig`; rustc `rustc_monomorphize/src/collector.rs`.

- Closure conversion: rustc alone types the environment as a variable
  filled after the body, in order of first mention; GHC and OCaml take a
  free-variable set after the fact. Taken: the variable, the order, the
  read through the binder. Differs: here the environment is a binder the
  callee declares (1.15), not a hidden type, and only tokens go in it;
  what is erased is captured as it is.
- Linear lambdas: Idris 2, Linear Haskell and Granule give a lambda no
  quantity of its own; the use of what it captures flows to where it is
  consumed. Here a lambda that runs captures no token at all, so a
  function value is a code address; the environment is how a token
  reaches it, consumed once by the callee that holds it.
- A function inside a constant: Zig and rustc make code of a function
  body only where it reaches runtime (a runtime call, an address taken,
  the final value of a constant). Taken for item 7.

## Order

1, 2, 3 (small, each with its program); 5 then 4; 7; 6. The rows'
programs go to `tests/` as each passes.
