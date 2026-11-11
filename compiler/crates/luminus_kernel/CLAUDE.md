# The kernel

The kernel is the oracle: it is shown a finished definition and answers
whether it stands. It only verifies. It searches nothing, chooses nothing,
solves no unknown and fills no hole, and it makes no list that it then
checks: what a check needs beyond the terms (a certificate, a fact about
levels) is written by whoever proposes the definition, and the kernel
checks it. Evaluating a term to compare it is part of checking.

It depends on `luminus_terms` and `luminus_structures`. Its instance of the
rules has no unknown, by type. `extern` is the only trust boundary.

## How it is laid out

- The rules are the methods of `Check<R>`, where `R: Run` is who runs
  them: evaluation (`evaluate.rs`), conversion (`convert.rs`), typing and
  the telescope (`typing.rs`), and the rules of a declaration (`admit.rs`).
  Each is written once. `Run` gives the terms of the block in work, the
  solution of an unknown, and what to do where a comparison meets an
  unsolved one, and is told each read of another block. What a later rule
  needs of whoever runs it, as a fact about levels, is a method of `Run`.
- A rule of typing owns the order of its steps and its checks, and is
  given the type of each part by whoever drives it: `call`, `function`,
  `function_type`, `eliminate`, `is_sort`, and for sequences, tuples and
  records `sequence` with `bind_statement` and `open_statement`,
  `tuple_type`, `tuple` and `projection`. The kernel's driver, `infer`
  and `check`, walks a finished term. An elaborator's walks the source. A
  new rule is written this way, so that it has both drivers from the
  start.
- A call is shown every argument. Its rule hands the driver each binder
  as a `Parameter`, with its default as a value under the arguments
  before it, so a driver that reads a source which leaves a binder out
  has what to write; the kernel's reads none of it. A default is checked
  against its binder by the rules of a function type and of a tuple
  type.
- A function with no value has for result the tuple type of no field,
  and runs.
- `class.rs` finds the class of a type, on its value and so after
  substitution: two answers, in the program and used once, each yes, no
  or not known. It says how a binder holds its value under its mark, the
  kind of a function type that states none, and whether a function type
  takes or gives a value used once.
- `count.rs` is the count of uses. A rule of typing says where each part
  stands before it asks its driver for the part, and logs what it binds
  and what is used; `Check::settle` replays the log of a member once the
  member is whole, and answers what it refuses. Both runs write the same
  log and replay it by the same code, so the kernel takes no count on
  trust. A use fills the slot of its local in O(1), and the branches of a
  `match` are joined on a trail of the slots they filled. A driver that
  walks a part later than where it stands marks the place
  (`Check::later`) and walks it inside `Check::resume`: its events are
  replayed where the part stands.
- `action.rs` is rule 6 of Rules. A block states on each definition
  whether it is an action, with a rank; the rule of a mention and the rule
  of a call log the reasons a body gives, the replay of the count keeps
  those that stand where code runs, and `stated_action` checks what is
  stated against them. `Check::call` has a verdict for the call: a term,
  or a new value. A definition that is an action does not unfold, and a
  part a rule looks at or gives to a binder holds no call that is no term,
  so what such a call gives is the name of a statement. Where whoever runs
  the rules has not decided a member (`Run::acts`), a rule reads it as no
  action and says where it leaned on that: the verdict `Undecided`, the
  binding marked provisional and whether its value was opened, and
  `Run::leans`.
- The rule of a statement that binds a name is `bind_type`, the walk of
  the value, then `bind_value`, so that a driver may bind other names of
  the sequence in front of it while it walks the value (`bind_in_front`).
- A driver tells a rule three things beyond the types of the parts:
  where the part is in the source (`Check::at`), that a part it walks
  before the rule is a subject (`Check::subject`), and that declarations
  are not whole yet (`Check::declaring`), since a `type` has its class
  with its last constructor.
- A sequence is one frame of the environment, filled statement by
  statement in a loop, by evaluation and by its rule alike. Its rule gives
  each name a binding: a local that has a value, equal to itself in O(1)
  and opened where a rule needs the value, as a definition is.
- A record, a tuple type or a `type` of one constructor, is taken apart
  by its fields alone: `eliminate` refuses it, and conversion has eta for
  it (`convert.rs`).
- An environment shows at least one value of its frame, so one scope is
  one environment (`value.rs`).
- An unknown is read in an environment: its value holds the environment
  cut to the binders it was made under, and its solution is a term
  evaluated there.
- `shape.rs` reads a value one level deep, and a body that is a sequence
  statement by statement, for whoever writes a value back as a term. No
  rule reads a value that way.
- `Kernel::admit` runs them over a frozen block with `Admission`, whose
  unknown is `Never`. It is the only maker of an `Admitted`.
- A check owns a `Region` (`value.rs`): the values, the pairs found equal
  and the types found. It is cleared between checks and no value outlives
  its check. `checkpoint` and `rollback` are for a run that tries a
  comparison and gives it up.
- A rule refuses with a `Wrong`, and never panics on a term: a term that
  cannot be typed is `Malformed`, and the bounds of a check give `Bound`.

## What the rules cover

Sorts, function types with the defaults of their binders, functions,
functions with no value, calls, definitions and their unfolding,
types with parameters and their constructors, `match`, sequences of
statements, tuple types, tuples, projections, and eta of functions, of
records and of types of one value. The class of a type, the marks, the
three kinds of function, the count of uses of every local, the erased
fragment, and rule 6 of Rules: a definition that is an action by its type
or by what its body mentions, the verdict of a call, a call through a
function value that is not known with its two exceptions, and a new value
that a statement names. A sort is compared by its class alone, and a type
belongs to a marked sort by its class.
Not there yet, of rule 6: a call under `constant`, a key and a function
the checker runs; a local with an address; that what a binder its type
calls through is given ends. A field a pattern binds out of a value held
`ghost`, where code runs, is not known to be held `ghost`. Beyond it: what
a proposition holds; levels, indices, positivity, termination,
propositions, tokens, arithmetic, the rules of computation.
