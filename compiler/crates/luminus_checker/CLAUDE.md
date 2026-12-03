# The checker

The source into terms. It searches and proposes: it runs the rules with unknowns over the block it is writing, and that run is the
one check of the block. Each statement ends in the rules, given the
bodies it wrote (`Check::statement_ends`), and the block too: the rules
run every judgment it owes there (`Check::block_ends`), which takes the
check, the checker says what they refused, reading the check that
ended (`Judged`, `Reads`), and the rules freeze and admit it
(`Judged::admit`), which refuses it where the checker said an error
(`ErrorsSaid`), a statement failed or a lemma states no rule: nothing
walks it again. It reads the
writer of the block and writes through the rules alone. It holds no rule of the
language and writes no term: each part it hands a rule is a `Typed` a
rule answered, at an `Expected` a rule made, and the rule writes the
node (`compiler/architecture.md`, Who runs the rules). A value it
builds of values, a goal or a part of a proof, is made by the rule of a
call over values (`Check::applied`, `tuple_at`, `give_fitted`), and a
goal is an `Expected` (`Check::as_type`). Where a rule does
not serve it, the rule changes in `luminus_rules`. Every part is
walked as a part of its own (`Checker::walked`, in `infer` and
`check_against`), whose record the rule that takes it places, so a part
whose place a later rule decides, as the scrutinee of a `match` that
the rows take, a field of a tuple that makes its own type, an operand
that is a part of the next, is held until then. A part no rule takes
is given up (`Check::given_up`).

What is written about a module is in the `//!` header of its file: what
it is for, the rule it runs, its cost and what it does not read yet.

## Crates

What a block is read from, its names, roles and blocks, is the crate
`luminus_names`, below the checker. The checker is six crates, lowest
first, each depending on those below it alone
(`compiler/architecture.md`, The checker): `luminus_checker_state`,
`luminus_checker_report`, `luminus_checker_asking`,
`luminus_checker_search`, `luminus_checker_tokens`, and this one, the
walk over the source, the top. The `CLAUDE.md` of each says what it is
for. This crate shows the command what it calls and no more:
`check_block`, `dump_core`, `MAIN` and `is_start`.

## Modules

- `arrays`: a list written where an array is expected.
- `call`: the entries of a call, a constructor, a tuple, a lambda and a
  pattern read against the binders of the callee.
- `casts`: a `match` on a proof written as a `cast` along an `ap`.
- `cells`: a binder with an address, a value in no place that is
  indexed, and a call of `alloca`, each as a cell in the frame.
- `constructors`: a constructor applied to its fields, with or without
  its type before the dot, and a record from its fields.
- `decide`: `decide(P)`, the decision the table gives for the head of
  `P`, read a step at a time, which a disjunction matches on too.
- `definition`: `check_block`, the statements of a block into a frozen
  block that is admitted by what its check kept, and the drivers of the rules of a
  declared type and of the body of a definition (`declared_driven`,
  `body_driven`).
- `ends`: the end of a statement and of a definition: what woke asked
  again, the stages run, a walk that chooses for itself, and what is
  still owed asked once more; a statement begun (`Unsettled`), ended
  once, and what it walked handed on only once it ended (`Settled`),
  which a step that reads a value as its statement left it takes.
- `environment`: the environment of a lambda (1.15): a binder of the
  type expected whose type is an unknown of a `tracked` sort left open
  when its statement ends, through which the body reads each token of
  the scope around, a name reserved in front at its first use on a path
  whose part is the field (`luminus_checker_tokens`, `waiting.rs`, `TokensStep::Kept`); the type solved to
  the tuple of those tokens once the walk of the body is done, its result
  whole; an end of the type of the environment waits for it. A callee declares the
  shape (`Kept: tracked Type = _`, `kept: Kept = _`, a function binder
  that takes a `Kept`); no name is read.
- `expected_types`: a declaration that plays a role checked against the
  role's expected type (`fits_expected`), whose names are roles while
  the walk reads it (`Reading`, `mention_in_text`).
- `expression`: the walk over an expression, each form asking the
  rule for it; the forms of a module of their own are walked there.
- `front`: a part that gives a new value, bound in front of its
  statement.
- `functions`: a function and a lambda, and the one reading of a
  signature (`Signature`), which serves a function in a body and a
  member of its own alike.
- `layer`: the top layer (`Walking`): what the walk alone holds, the
  meetings, the constructors of the block and where they were written,
  the members blocks bind and what they close over, the shapes of the
  `type`s nothing binds, its logs, what lives for its statement, and the
  walks that wait, each named by its index from the unknown it waits on
  (`Waits::Walk`).
- `labels`: the code after a part that jumps out of itself, a label
  bound in front of its statement whose entry is the part, with the
  drivers of a label (`label_bound`, `label_ended`).
- `literals`: numbers, floats, lists, a value repeated, vectors, strings
  and the address of a constant.
- `local`: a member a block binds by name, written over the locals it
  mentions, a `type` that nothing binds as the block of its shape, and
  the label of a `type`.
- `logs_declared`: the monoid of each log a former declares, written as
  a member of its own over the former's binders up to its index, and
  stated on the former (`Stated::logs`).
- `loop_heads`: the decision of the parts of a loop's head over the
  paths, each call of the loop a path (`path`, `decide`), and what a
  step that fails at a call says (`failing`).
- `loops`: a `loop`, a function in a body that calls itself, the
  jumps to them and what a join point is handed, with the driver of the
  end of a join point (`join_ended`).
- `measure`: the measure the checker finds where a part calls itself
  and no list of its binders goes down: a loop, a function in a body, or
  the definitions of the block of a cycle, walked again with a fuel.
- `meetings`: where the paths of a block, a `match` and a loop meet,
  and the tokens their ends leave; an index at a log that differs is
  its start joined with what each end added (`Opening::Entries`).
- `operators`: an operator and a function of an operation, each the
  operation at the number of its operands, the machine's and the
  float's.
- `paths`: the one end of a path, whatever ends it (`closed`): its
  value made, then the scope it leaves closed, each access a `Frozen`
  thawed there frozen again and each cell ended, the last bound first
  (`close`, which the end of a statement runs too); every giver of the
  value of a path takes the `Closed` it makes.
- `places`: a path of the source as one place, a root and its steps,
  read, written and addressed; and which binders have a cell.
- `records`: a write to a field of a local with no address, at any
  depth, and the local used whole after it.
- `refreezing`: the call that freezes again an access a fact thawed.
- `root_module`: `main` of the root module of a build, its type, where
  it may be named, the binders its body is entered under, the access to
  each cell of static memory of the program among them, and what it
  leaves at each exit, which the rules take (`Check::left_in_main`).
- `rows`: the rows of a `match` and of a binding by a pattern, written as
  the one level of constructors the core sees, the driver of the
  rule of each split they write (`split_driven`).
- `servers`: a call of a loop that is a turn of a server loop, whose
  turn did an event `Observable` holds of, and the `Effects` it gives
  through `progressed` (`language/values.md`, How it ends, 4).
- `signatures`: the binders of a function type as the source writes
  them, walked by the drivers of `function_drivers`.
- `some`: some value of a type, which is a tuple type to the rules,
  told by its shape (`Check::some_type`): where one is formed, packed
  and gone through, and the some-type a local's cell is at (`of_cell`).
- `starts`: a write or a binding that starts a constructor, a value with
  an entry `.Uninitialized` at any depth: the cell cut at the constructor
  with its shell keeping it, each field given written in its cell, an
  erased or `tracked` one bound with no name for the mend of the shell
  (`Logs::started`), and a local bound so given a cell made empty.
- `statements`: a block and its statements, written as one sequence,
  and a statement whose value fails standing for what follows as a
  value of the type it declares (`failed`).
- `steps`: a step of the walk that reads a type not known yet, kept by
  the walk (`Walking::keep_walk`) on the unknown it waits on, the
  one drain that takes up a walk woken, and a step the search for
  tokens kept in turn with them (`drain`, `part_ends`), and what one
  chooses for itself where its statement or its definition ends
  (`Chosen`), walked by the rule of its form, which cannot wait again.
- `tags`: a `match` on an address: the scrutinee is the value in the
  cell read for its tag through the access or the shell at the cell, and
  a catch-all name names the address.
- `tuples`: a tuple type and a tuple value.
- `waits`: a call of a loop that is a turn that waits, on an
  observation of a signal the loop names, and the wait it gives
  (`language/concurrency.md`, A turn that waits).
- `writes`: a write to a local, a part that writes, the ends of a part
  (`Ends`, `exit`, `hand_on`), and the scope rebound over the binders of
  a loop, written by `Rebinding` (`luminus_checker_asking`, `heads.rs`).

## Across modules

**Unknowns and the end of a statement.** `luminus_checker_state`, `unknowns.rs` holds the unknowns
and what waits on them, `luminus_checker_asking`, `unify.rs` solves them and `luminus_checker_tokens`, `stages.rs` fills what
a statement left open, one stage after another: the value of a type of one value
(never a token, which only the search builds, where no candidate answers
and its constructor is visible: what a value stage may fill is read from
the class of the unknown's type, `ValueOpen`, never from the role it was
made with), the search (`tokens`), which a request whose type waited is
offered once its type is known, as where its statement ended, the table of instances (`operators`), a
hypothesis, and the deciders of goals, which `luminus_checker_search`, `deciders.rs` asks through
one driver, each decider in the module of what it decides (`decided`,
`equality`, `judgment`, `contents`, `valid`, `disjunction`), with a
contradiction and cases (`cases`) asked after any of them. The arithmetic
and the closure read the rules with a condition through one matcher
(`conditional`). A stage
decides an unknown only in the scope it was made in. An attempt takes no step woken and no
unknown left open below its mark (`luminus_checker_state`, `unknowns.rs`, `Floor`). An attempt that is given up takes back the
rules' checkpoint, where the writer stood and every field of the
checker's state an attempt changes, each by its mark: a table changed in
place by its trail (`luminus_structures`, `Trail`), at the cost of what
the attempt changed (`luminus_checker_state`, `checker.rs`, `CheckerState::mark`, which
names each field), a sequence a statement was written in front of by
its own mark (`luminus_checker_tokens`, `in_front.rs`, `take`; the rules'
`Sequence::mark`), a member reserved and declared by no rule with its
place (`give_up`), and a frame pushed before the attempt is refused
where the attempt would pop it (`Context::pop`), so a rule a driver dropped between two steps leaves
nothing open past it and nothing the attempt wrote is read after it. An attempt is a closure (`attempt`, `Tried`): what
it keeps comes out as it is, and of one given up only what is `Leaves`,
a type that holds no value of the region, so nothing the attempt made is
read after it is gone. A search that holds several open across a loop
takes a stack of them that a closure ends (`attempts`); the raw attempt
is private to `luminus_checker_state`, `checker.rs`, so none is left
open on a path that returns early.

**What is entered is left.** A flag, a field or a place a walk sets for
its own extent is a setting (`luminus_structures`, `setting.rs`),
put and put back by one bracket, `with`, whatever the walk answers: the
fields of the statement in work (`layer.rs`, `SelfFunction`, `Body` and
the others), what `self` names and the names a block binds to modules
(`luminus_checker_state`, `checker.rs`, `SelfValue`, `NamesOfBlock`,
which puts nothing, since the block's statements bind the names, and
puts back the version that stood as the block began), a statement read
apart (`statement_apart`), where the walk stands (`Surroundings`), where the
search stands (`path_index.rs`, `StandingAt`), the end of a statement
and of a definition (`unknowns.rs`, `StatementEnding`; `Finishing`), a
sequence lent to a block (`statements.rs`, `Lent`), the value each part
in work gives while a body is read under the binders of a join point
(`writes.rs`, `ValuesOfEnds`), the closure asking the arithmetic
(`luminus_checker_search`, `layer.rs`, `Closing`) and the budget of the
question in work, which only the outermost goal puts
(`BudgetOfTheQuestion`; `deciders.rs`, `searching`). Settings set
together are a tuple, put in order and put back the last first; the
rules set theirs by the same bracket. A part in work is a frame pushed and
popped by one closure (`luminus_checker_state`, `context.rs`, `framed`;
`layer::framed` of each layer, `in_front::in_sequence`,
`environment::within`, `asking::call_in_work`), and the sequence in
front is taken and put back by one (`in_front::with_sequence`). Only the
frames that outlive the function that pushes them are pushed by name,
each push giving a `PushedFrame` of its kind that only its pop takes
(`luminus_checker_state`, `context.rs`): the fuel (`measure.rs`,
`begins`), the end of a part in work (`writes.rs`, `ends_begun`) and the
label of a `type` (`local.rs`, `label_kept`).
What a definition names, from its start to
the end of its statement, whose start names nothing again, is set by
`name_definition` and `name_self_value`.

**Visibility** is two lookups and nothing else. A name of another module
is read through `Module::field` (`luminus_names`, `names.rs`), which answers LUS1005 for
one that is not `public` and LUS2011 for one the module has not. A
constructor is written through `CheckerState::may_write`: where a value is
built (`constructors.rs`, `constructing`), a branch is written (`rows.rs`,
`arms`) and a pattern opens a record (`rows.rs`, `opens`). A field path
reads through any constructor a field that is copied, and is LUS4022 for
one used once (`expression.rs`, `taken_out`).

**Roles.** A member of the library the rules or the checker read plays
a role, a variant of `Role` (`luminus_names`, `role_table.rs`), read by one lookup
(`luminus_checker_state`, `roles.rs`). A
declaration under `std` plays one by `#[role(name)]` (`luminus_checker_state`, `attributes.rs`):
a second declaration is LUS1007, a shape the rule does not read LUS1015
(`definition.rs`, `state_role`, which states what the row of the role
says the rules know it as), and a form whose role the run lacks is
LUS1004, naming the form. A role the checker writes into terms carries
the type it is read at, as source text in its row, and a
declaration of another type is LUS1015 at its attribute (`expected_types.rs`,
`fits_expected`). A call the checker writes fills a written binder by
its place and a binder with a default by its name
(`expression.rs`, `call_with_defaults`), so the names of a role's
binders with a default are compared there and those of its written
binders are the declaration's. A rule that asks for a member
by the member its role names, an instance it reads, or `Content` and
`List`, reads it by its row in the data the check is given
(`luminus_rules`, `stated.rs`): the members of each module by row
(`Names::rows`), of the module of each block (`Program::rows`) and of
the modules of roles below (`Below::rows`). The rows it asked are told
back, and what each rests on, a role read or an instance whose
declaration failed, is read where the statement ends (`luminus_checker_state`, `roles.rs`,
`rows_told`).

## Tests

A test of what the compiler says of a program is a program of
`tests/elaboration/`, or of one of the folders below:

- `tests/usage/`: the classes, the marks and the count of uses.
- `tests/actions/`: rule 6 of Rules.
- `tests/levels/`: universe levels.
- `tests/inductive/`: a `type` with indices, positivity and some-types.
- `tests/matching/`: the rows of a `match`, refinement, `else` and two
  `match`es that wait.
- `tests/propositions/`: proofs that convert, hypotheses in scope, rule 4
  and the classical module.
- `tests/literals/`: numbers, lists, the functions computed on closed
  numbers and the arithmetic of conversion.
- `tests/arithmetic/`: decided arithmetic.
- `tests/judgments/`: the judgments read off a type.
- `tests/operators/`: the operators at the numbers, as propositions and at
  the integer types.
- `tests/equality/`: the rows of `Equal`, casts, quotients, equal types
  and decided equality.
- `tests/constants/`: keys, constants and what the checker computes.
- `tests/memory/`: layouts, addresses and cells.
- `tests/concurrency/`: invariants, what an atomic region admits and the
  orders of the atomic instructions.
- `tests/externals/`: what crosses to C, and one C type for each
  symbol.
- `tests/traits/`: the table of instances, the functions of operations
  and a name standing unapplied.
- `tests/termination/`: recursion, cycles, a fuel and when a definition
  unfolds inside its block.
- `tests/modules/`: paths, visibility, the prelude, roots, cycles of
  modules and rules across modules, each a folder of several files.

`tests/checker.rs` holds what no program shows: the grouping, the
bytes of a string where nothing runs, the site of a value
written back, a sequence written back, a body
of thousands of statements on a stack that may not grow, thousands of
calls that each leave a binder out and hold a part that waits, a cycle of
thousands of actions with the rank of each, which ends by a list the
block states, the lists found for a cycle, a `match` of a few rows over a
type of thousands of constructors, thousands of bindings with `else` in
one sequence, a pattern nested sixty deep, programs shaped like
mathematics at a size and at twice it, with what their blocks state of
levels, and what a number costs: a sum and a product of numbers of
thousands of digits within one bound of steps, a computation in steps
that follow the bits, and a list of a million items as one literal on a
stack that may not grow.
