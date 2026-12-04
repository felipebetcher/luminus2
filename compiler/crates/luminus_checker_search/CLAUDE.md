# The search for proofs

The layer of the search for proofs (`Searching`), over the askers
(`luminus_checker_asking`): the one driver of the deciders and each
decider in the module of what it decides. It shows the layers above the
driver, the deciders and the decisions of the table; its fields are
private to this crate.

What is written about a module is in the `//!` header of its file.

## Modules

- `cases`: proof by cases, the stage of the driver where no decider
  proved a goal that waits on a `match`: what it waits on split, each
  case asked of the driver again, a value that is no variable taken over
  by one and the proof the `match` on the value itself; what a branch of
  a proof by cases binds, read off the probe (`case_bound`), which every
  maker of a case asks; the splits a decider names
  (`deciders::Split`), whether a call is inverted (`inverse`), and the
  walk for what a value waits on by a `match` (`waited`), which the
  search for tokens reads too.
- `conditional`: the rules of computation with a condition, read by the
  two decided procedures: matched by the rules' tree modulo the
  classes of a congruence closure, at the calls it reads and at those
  the goal and the equations write (`luminus_checker_search`, `equality.rs`, `written_calls`), each
  match tried once for its rule and the classes it binds, none made
  where the closure holds its right side already, each condition a part
  of the goal, asked of the procedures alone where it has a decision
  and split on it where they leave it open, no instance made while a
  condition is asked, each instance an equation given to the closure and never
  a hypothesis of the arithmetic, which is told what the closure proves
  of the terms the two share; and the rules of a goal
  (`Gives`), each proving a goal of its head under its conditions
  (`by_rules`), which the driver asks where the decider of the head does
  not prove it.
- `contents`: the deciders of `Full(content)`, which a read asks, a
  content brought to a constructor by the closure where it is none as
  it stands, of `Filled` and of `FilledCells`, by the type then the value, a record
  field by field, each question a part of the goal; and the length of
  a list that is an array.
- `decided`: the decider of a goal of arithmetic.
- `deciders`: the interface every decider answers through, the table of
  deciders by the role of a goal's head, and the one driver: the
  refinement, a function type opened, the proof found as parts and
  written once (`Goal::part`, `Goal::named_part`, a part of function type
  under its binders), a hypothesis of the goal's type where no procedure
  takes it (`Goal::hypothesis_of`, which a decider of a goal form asks
  first), the rules of the goal's head, the wait, the
  contradiction, cases and the failure. A failure is built only there
  (`Failure::refuted`), and the driver takes it as one only where nothing
  its reading met waits on an unknown not solved yet; otherwise it
  waits, asked quietly too (`Stop::Waits`). A failure keeps what
  its message is made from (`Said`), made where it is reported or
  before the walk leaves where its values print as they did; a quiet
  asker keeps of it only what it reads, by its type. The budget of a
  search is the question's, made once (`searching`) and spent through
  the goal (`budget`); a goal asked quietly reads the scope where the
  walk stands, so no decider asks one. A hole a part leaves to the
  stages says the part's error where it fails (`Failing`).
- `decisions`: an operation as the field of an instance (`held`), and
  the decision the table gives for the head of a goal
  (`decision_by_head`, `decision_value`).
- `disjunction`: the decider of a goal whose constructors hold only
  goals, as `Or` and `Lexicographic`.
- `equality`: decided equality, and its explanation written as a proof;
  a value brought to the constructor its class holds (`constructed`);
  the equalities of the terms it and the arithmetic share, until
  nothing is new (`Exchange`), each pair of numbers asked of the problem
  the question holds (`held`).
- `held`: the problem of decided arithmetic one question holds: its
  hypotheses read once, what the checker states of each atom read
  once, each goal stated after a mark and taken back, and the pairs of
  numbers the closure asks of looked at in a solution of the problem
  first (model-based theory combination).
- `judgment`: the decider of the judgments read off a type, `Objective`,
  `Splits`, `Capturable`, `NoSize`, `Plain`, `NoMask` and `OneValue`: the walk
  of a finished term with the facts of the scope as data, and each premise of an
  instance that is no judgment it hands back searched, in its order, as a
  part of the goal (`Goal::named_part`).
- `layer`: this layer (`Searching`): the budget of the question in
  work (`QuestionBudget`), the calls whose conditions are decided,
  whether the closure is asking the arithmetic, and the holes that wait
  with what decides them again or says their error (`fails_saying`).
- `token_facts`: what the checker knows of the tokens it holds, the five
  facts of `memory.lus`, each a look the checker writes where a decided
  procedure reads a term an access holds, found by one lookup in the
  index of the scope (`luminus_checker_asking`, `unify.rs`, `by_root` and `by_term`): the
  arithmetic at its atoms (`of_atoms`), the closure at its nodes in the
  rounds of the rules with a condition (`instances`).
- `valid`: the deciders of `Valid(T, bytes)` and `Kept`.
