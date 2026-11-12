# Phases

The compiler is written one phase at a time, each by one session, in the
order below. Session #494 coordinates: it starts each session, agrees its
plan and reads what it built.

## How a phase runs

You are the session of one phase. The first message names it.

1. **Read.** `README.md`, `CLAUDE.md`, `compiler/architecture.md`,
   `scratchpad/foundation/README.md`, `cache.md` and `levels.md` beside it
   (what the user asked of the cache and of levels, and what was measured:
   hypotheses to weigh, not rules), the `CLAUDE.md` of each crate you touch
   and its public types, and the parts of `language/` your phase implements.
   `language/` is the specification. The earlier compiler is in
   `/Users/me/dev/luminus/compiler` (crates `lus_*`), for reading only: it
   shows what was tried and what it cost, and none of its code is kept. Its
   syntax and some of its rules are older than `language/`.
2. **Research** the best known way to do each part of the phase, wherever
   that is: papers, provers, compilers, databases, build systems, solvers,
   any code. Read the source or the paper itself for what you rely on. The
   pointers a phase gives are places to start, not the limit.
3. **Answer with a plan** and end your turn. The plan is short, about a
   hundred lines: the public types, the main functions, the algorithm of
   each part with its cost in time and in space and where it comes from,
   what you weighed against it, and how it joins the crates that exist and
   the phases to come. Say which of what you cite you read and which you
   only recalled. The plan states what you decided and why. It is not a
   list of questions: the coordinator reads it for a wrong direction, and
   answers "build" otherwise.
4. **Build**, then report in about forty lines: what exists now, what you
   decided on the way and why, what you left out and why, what the next
   phases should know, and the defects you met (below).

**A defect is a question about the structure.** For every defect you met,
in code of an earlier phase or in your own before it was committed, say
in the report its shape (what kind of mistake it was, not its story) and
whether the structure made it possible: two places that must agree, a
fact kept in fields nothing ties together, a state a function must
remember, an answer used before it is final, a default that a new case
falls into. Where it did, and the fix that makes that shape impossible to
write is within the phase, make that fix rather than the local one; where
it is not, say what it would be. A defect fixed one at a time comes back
in the next phase.

**The decisions are yours.** This codebase is yours, and so is the design
of your phase. Where you have the argument, decide: a layout, an
algorithm, a name, a change to what an earlier phase built, a rule of
`language/` whose right reading is clear, a line of
`scratchpad/foundation/README.md`, `cache.md` or `levels.md` that what you
found shows to be worse. Write the decision and its reason where it
belongs and go on. Bring to the coordinator only what changes which
programs the language accepts with no clear right answer, or what
contradicts something the user said (`README.md`, `CLAUDE.md`, the "What
the user asked" parts of the notes). When the coordinator raises a point,
weigh it as you would your own: take it, or say why not and go on.

**Finish the phase.** Do not stop while work of the phase is still owed.
A status note is welcome, but carry on without waiting for an answer to
it. If you notice yourself offering to wait or asking whether to go on, go
on to the next part. An error, a timeout, a failing tool or an empty
result is an ordinary obstacle: find its cause and work through it. Stop
early only where the phase cannot move without the user, and say plainly
what is missing.

**Write for a reader who was not there.** The plan and the report are read
by someone who saw none of your tool calls. Put what matters first, in
whole plain sentences, with one name for each thing and no name you made
up during the work left unexplained.

You do the work yourself. For exploring code or for research you may use
in-process agents (the `haiku`, `sonnet` and `opus` agents of the Agent
tool), and you start no Board session for it: a research session went on
to start agents of its own, on a larger model than itself, which is two
hand-offs for one question. An agent you start does the reading itself
and starts no agent; say so in its brief. Use the smallest model that can
answer: `haiku` to find and fetch, `sonnet` to read and compare, `opus`
where the question needs judgment. Check at the source what they bring
before you rely on it.

What is asked of the code:

- The best version found, above all for an algorithm whose cost grows, a
  data structure and a type that rules a wrong state out. No shortcut
  stands in for it, and no case is handled apart where a general rule
  covers it. A design is for every program that can be written; the
  library is evidence only.
- `CLAUDE.md`, "How a design is judged", holds the principles a plan and
  its code are read against. Say in the plan, for each part, what repeats
  and where it is held or done once, what is derived and not stored, and
  what a kept answer depends on. Nothing is compared with the earlier
  compiler.
- One implementation of each thing. Before writing a function, look for
  the one that already does it and widen it. Rename and reshape what
  exists whenever that leaves the whole simpler.
- The data structures are designed for the whole language, even where the
  phase implements a part of its rules.
- What `CLAUDE.md` says: whole words for names, time and space at the top
  of each algorithm with its source, the `CLAUDE.md` of a crate says what
  the crate is for, `compiler/architecture.md` what spans crates.
- A rule you find wrong, missing or ambiguous in `language/`: fix the text
  and list it in your report.
- When your phase builds what `scratchpad/foundation/README.md` lists as
  settled and not built, or closes what it lists as open, edit that file.

What is asked of the process:

- One build or one test run at a time on this machine; it has ten cores
  and other work runs on it. `cargo` is in `~/.cargo/bin`.
- Check lightly. While you iterate, run the one test that concerns the
  change. Before you report: `cargo build`, `cargo clippy` and `cargo fmt`
  clean over the workspace, and the tests of your phase pass.
- A test is a program and what the compiler must say of it
  (`tests/CLAUDE.md`). Before the compiler reads a program, a crate is
  tested by a few Rust tests through its public interface.
- The test of meetings runs with the suite before you report
  (`tests/CLAUDE.md`, The test of meetings): `cargo test -p luminus_cli
  --test meetings -- pairs`. A phase that adds a feature gives it its
  row in the table and, where it can be one, its rewrite; the test says
  so when the row is missing. The lines of `tests/meetings/waits.txt`
  that name your phase are yours to fix. A failure it raises is read: a
  defect is fixed at its cause, in your phase or, where it is the work
  of a later one, written there with that phase.
- Commit on the current branch, in commits that each say one change
  (Conventional Commits, with a body, no attribution lines). Do not push.
- Leave nothing behind that is not of use: no dead code, no file of notes
  outside `scratchpad/`.

## The phases

A phase is marked done here by the coordinator. From phase 5 on a phase
is one part of the language taken whole: its rule in `luminus_kernel`, its
driver in `luminus_elaborator`, its errors, and its programs in `tests/`.
The sections named are where `language/` states it. A session may move
the boundary of its phase, with the reason in its plan: take from a later
phase what its own cannot stand without, or leave to one what does not
fit.

### Block 1: the slice

From a `.lus` file to "the kernel accepted it", for functions, inductive
types and `match`. It settles how terms are held, how the rules are shared
by the kernel and the elaborator, and how a test runs.

1. Done. `luminus_structures`, `luminus_terms`, `luminus_kernel`: terms,
   values, evaluation, conversion and typing.
2. Done. `luminus_syntax`: the lexer and the parser of the whole grammar.
3. Done. `luminus_diagnostics`, `luminus_cli`, `tests/`: errors as data,
   and the runner of the tests.
4. Done. `luminus_elaborator`: the slice from source to terms, on the
   kernel's rules, with unification.

What phase 1 leaves to those after it:

- A value made after a checkpoint is not used after its rollback, and
  nothing checks that yet.
- Block 2: two `match`es that wait are compared more coarsely than
  `theory.md` says; a constructor with indices is refused; the declared
  type of a member mentions only the members before it; `Run` has no door
  for a fact about levels yet, and a sort holds no level.

What phase 4 leaves to those after it:

- A new rule of typing is a method of `Check<R>` that is given the type of
  each part by its driver (`luminus_kernel`, `typing.rs`), with the
  kernel's walk over terms as its first driver. The default of a binder is
  still checked by the kernel's driver alone: it moves into the rule when
  the elaborator reads defaults.
- A call of a function written in place has no term the kernel can type,
  and is LUS9003 until a binding is a term.
- Block 2: the entries of a call and of a pattern go by name or by
  position by the class of the callee; until then both are read. A
  sort written back gets a new site, since a value holds no level. The
  variables a quote makes for the fields of a branch have a sort for a
  type, which no rule reads.
- Block 3: an unknown read outside the environment of its scope waits
  (`luminus_elaborator`, `unify.rs`), and the rule of a call with implicit
  binders leans on solving it there. A rule that waits, other than a
  comparison, is "cannot infer" where it stands: postponing the walk of a
  node is one more kind of what waits on an unknown, and needs the scope
  kept as a chain, since the binders around the node may have closed. A
  sequence of statements is to be one form of many bindings, walked by a
  loop in the elaborator, the kernel, quote and freeze. The grouping into
  blocks reads tokens, so a local that hides a name of a cycle joins the
  cycle; the exact walk needs every binding form. A term in a message is
  not written yet.
- Block 7: `check` elaborates the blocks of a file in order and the files
  at the same time. A queue of the blocks whose mentions are ready, and a
  record taken in place of `elaborate`, enter at that call;
  `Elaborated::reads` is what a record would hold.

What phase 5 leaves to those after it:

- A block of statements is one term, `Sequence`, of two kinds of
  statement: `Bind`, one name with its type and its value, and `Open`, one
  name for each field of a record. A new kind of statement is a new tag
  in the head word of a statement (`luminus_terms`, `store.rs`) and a rule
  beside `bind_statement` and `open_statement` (`luminus_kernel`,
  `typing.rs`). A binding with exits, and a pattern on a type of several
  constructors or with an index, are a `match` that goes on with the
  block: a statement of that kind keeps the block flat.
- A name of a sequence is a binding, a local that has a value
  (`luminus_kernel`, `value.rs`). Whether the value is a call that is no
  term is decided inside `bind_statement`, which then gives a variable
  with no value: the form does not change. The count of uses has one slot
  for each name of a frame. `mutable` on a local is a new `Bind` of the
  same name, and the written variables of a loop are its parameters.
- A record is a tuple type or a `type` of one constructor, and is read by
  its fields alone: `eliminate` refuses it. `Check::record` is where a
  type is told to be one: an index, a quotient, and which fields of a
  proof are read enter there. `has_one_value` (`convert.rs`) is where a
  proposition and a token become types of one value.
- A function and a tuple are checked against a type and never have theirs
  found. Where the kernel must find it, the elaborator binds the value
  with its type in a sequence (`with_its_type`). A tuple opened in place is
  written back as its fields.
- An environment shows one value of its frame at least, so the scope an
  unknown was made in compares equal however its frames were filled.
- The names of a pattern, and of a tuple, go by name where they write
  `name =` and by position otherwise; `(name)` alone on a tuple of several
  fields is the field of that name. The class of the callee decides it in
  phase 7.
- Block 2: a block with no value needs `Unit`. A tuple with no type to take whose
  later type names a local that two fields hold needs `Equal`. A field
  through a some-type is not read. The names of a statement that opens,
  read back by quote where the value does not wait, have a sort for a
  type, which no rule reads.
- A comparison that computes through a chain of bindings or of
  definitions nests one level for each link
  (`scratchpad/foundation/README.md`, Open).

What phase 6 leaves to those after it:

- The class of a type is `Check::class_of` on the value of the type
  (`luminus_kernel`, `class.rs`): two answers, in the program and used
  once, each yes, no or not known. How a binder holds its value is
  `Check::held`, of its mark, its type and the value it is a field of.
  Whoever erases, lays out or searches reads these, and adds no rule of
  its own.
- The count of uses is a log the rules write and `Check::settle` replays
  (`count.rs`). A new rule that asks its driver for a part says first
  where the part stands (`enter_held`, `enter_erased`, `enter_result`),
  logs each local it binds (`bound`) and, where its branches meet, the
  start and the end of each. A driver says where a part is in the source
  (`Check::at`) and announces what it walks before the rule that takes it
  (`Check::subject`). A loop that carries tokens across turns is a join
  of the path into the loop and the path of a turn; a token the search
  fills is a slot the fault "never used" names.
- The slot of a local splits by field where a path names a field, and a
  pattern that opens a local binds names that are those fields of its
  slot. Two branches that use one record, one whole and one field by
  field, are refused as disagreeing: phase 23 reads them as one.
- Phase 7: a class that waits on an unknown when a statement ends is
  "cannot infer" (LUS2002). The kind of a function type written in a
  field of a `type` is found from the constructors declared so far, and
  is refused (LUS2002) where the whole `type` gives another. Whether a
  function type takes or gives a value used once is found again at each
  call, O(its binders): it is kept nowhere.
- A `match` binds every field of a constructor as a new local, so a
  field used once that its pattern leaves out is "never used".
- Phase 11: `proposition` is counted as `ghost`, and a type is known to
  be a proposition where its declared sort says so or where it is a
  tuple of propositions. What a proposition holds (rule 4 of Rules,
  LUS2045, LUS2047) is not checked.
- Phase 12: a constructor is private by what its module exports. The
  class a `type` states is read here; who may build a value is not.
- Not read yet: a mark on a declaration (`external page: ghost u64`),
  which a term has no place for; a declared value of a `free` type that
  is no address, and one of type `Empty` (LUS2031); a tuple with no type
  to take that marks a field `ghost` where its value is held so; a token
  with no name, `Exited`, and a binder of type `Unit` left out of a call.
- The kernel blames what a declaration owes of a class on the last
  member of its block, since the classes of a block are asked once every
  member is declared.

What phase 7 leaves to those after it:

- The end of a statement is one function, `settle_statement`
  (`luminus_elaborator`, `unify.rs`): each unknown the statement made
  that is still open goes to the first stage that answers for it, in the
  order of `syntax.md`. The stages with no filler are named there. Phase
  24 fills a token (an unknown of role `Token`, which no comparison
  solves and which is LUS9003 today) and the `tracked` result tuple found
  at each exit; phases 11, 15 and 17 a hypothesis in scope, an instance
  and a decided goal. A filler answers a value for an unknown and adds no
  pass. An unknown says what it stands for (`Role`), and LUS2002 names
  the binder.
- A step of the walk that reads the head of a type asks first whether the
  type waits (`Check::waits_on`) and, where it does, is kept as a `Step`
  (`walk.rs`) and taken up from its start. A new form that reads a type
  the same way adds a `Step`, and walks nothing before it asks. A walk
  taken up runs in its own scope with the count's log spliced where it
  stood (`Check::later`, `Check::resume`).
- A rule that takes arguments hands its driver a `Parameter`
  (`luminus_kernel`, `typing.rs`), and whoever reads entries goes through
  `read_entries` and `argument` (`call.rs`): an operator of phase 13 and
  what the search builds are calls written this way, and find what they
  leave out the same way. The invariants of a `loop` are binders read so
  too.
- "No value" is the tuple type of no field, which no source writes: the
  result of a function with no `->`, and the type of a block with no
  value (`Check::gives_nothing`). `syntax.md` says a list of none is the
  prelude's `Unit`, a `type` of one constructor with no field. The two
  are different types, both with one value, and they meet in two places
  once a program imports the prelude (phase 12): a block with no value
  where a `Unit` is expected, which `block_value` refuses today
  (LUS2012), and a function with no `->` given where `-> Unit` is asked.
  `Check::one_value` builds the value of either, so the first is one more
  case of `block_value`; the second is a question for `language/`.
- A name held `ghost` by the class of its type alone is no erased
  position: only an argument for a binder held `ghost` and a name written
  `ghost` are (`count.rs`, `Given`). A `_` asks where it stands
  (`Check::standing`).
- Not built: the warning LUS2053, which needs what a proposition, a fact
  and a trait are; the value unification would give in LUS2021, which
  needs a term written in a message; keys, some-types, the written
  trace. A default on a field of a constructor is not judged against
  whether the field runs, since the class of a `type` is known with its
  last constructor.
- A declared type, and the signature of a definition, are closed before
  the body is read: a `_` there that nothing in the type fixes is
  LUS2002, whatever the body would say.

What phase 7a leaves to those after it:

- Whether a call is a term is the verdict of `Check::call`
  (`luminus_kernel`, `action.rs`), and whether a definition is an action
  is `Read::acts` of its block. Whoever erases, lays out, runs code in
  the checker or emits it reads these, and adds no rule of its own. A new
  reason for a definition to be an action is one call of `Check::reason`
  where the rule stands: phase 22 logs one where a local with an address
  is bound.
- Phase 14: a key, a binder of type `constant T` and a function the
  checker runs enter `Check::known` and `callee_verdict` as values that
  are closed; a code address given to a key at a place whose type shows
  no action is refused there. A call under `constant` stands for its
  value form and logs no reason.
- Phase 10: what a binder its type calls through is given is checked to
  be known and to run no action (`CalledThroughNotKnown`); that it ends
  is not.
- Phase 16: a loop is a function called where it is written, so its call
  has a verdict as any other, and a `match`, a block or a loop that
  changes an outside local is one more thing `front::named` binds in
  front.
- Phase 24: a part bound in front of its statement is a name of the
  scope with no source name, whose text is the part as written
  (`front::as_written`); the fields it leaves are reached through it.
- Phase 27: a call that is no term stands only as the value of a
  statement or as the result of a body or a branch, in the order it runs.
- A new form that walks a part and then gives it to a rule asks
  `front::named` after the walk, and a new body that is a block of its
  own is walked inside `front::body`. A term kept across the walk of a
  later part is raised (`Elaboration::raised`) before it is used.
- A field a pattern binds out of a value held `ghost`, where code runs,
  is not known to be held `ghost` when a call through it is judged: the
  rule that binds it does not know yet how its value is held.

What phase 8 leaves to those after it:

- A rule that needs a fact about levels asks `Check::levels_at_most` or
  `levels_equal` on the levels of two sorts (`luminus_kernel`,
  `level.rs`), and never a door of `Run` itself. A new form that is a
  type says the level it stands at in the sort it gives: one level, some
  steps up, or the `max` of its parts (`Region::highest`, `raised`). A
  rule that makes a sort for a place where no level is read, as an
  elaborator's walk does for the type of an unknown, uses `Value::sort`.
- The elaborator's walk keeps no level and asks none: `Run::fact` and
  `Run::one` answer yes for it. What a block states is what the kernel's
  walk kept when it admitted the block (phase 12c, below): the
  elaborator shows each block that stands to the kernel before it
  shares it, and reports a refusal that is no cycle as the kernel's
  (LUS7001).
- A mention of a block with a level writes a site (`Elaboration::site`,
  which keeps where it was written for LUS2006), and one of a block with
  none (`Block::has_levels`) writes no site. A mention written back keeps
  the site, or the path, of the reading its value stands at.
- A comparison that is tried and may be given up inside the rules marks
  what it keeps (`Run::facts_mark`) and gives it back (`facts_undo`) with
  the pairs found equal since.
- Phase 11: `places` (`level.rs`) is where a site in a proof becomes
  irrelevant, and where `cast` and `ap` add no constraint.
- Phase 22: the levels of the program. A cell of static memory is the
  first term that names one. Each needs one rank across the blocks of a
  run, where a level of a block has a rank for each block that reads it.
- Block 7: a block exports its `Levels`; a path is a list of sites, so it
  is numbered by first appearance as it stands. What a block read of
  another's levels is the ranks and the edges of that block, for a path
  it raised.

What phase 9 leaves to those after it:

- A branch learns by definitions made in place. A rule that reads a
  variable reads what a branch defined it as wherever it opens a
  binding, with nothing more to do. What is kept across the end of a
  branch must not have been found under it: the region forgets the
  unfoldings, the pairs found equal, the types and the classes found
  under a refinement when it ends (`luminus_kernel`, `value.rs`), and a
  new table of answers is forgotten there too.
- A driver that leaves work for later keeps `Check::refinement` with it
  and stands under it again (`refine_to`): the elaborator does for a
  comparison and a walk that wait (`elaboration.rs`, `stand_under`), and
  an unknown keeps the one it was made under.
- Phase 10: the fields a branch binds are `Offer::fields`, each a
  variable or what the unification defined it as; which argument of a
  call is one of them, or a field of one, is what makes it smaller. A
  statement that takes a value apart binds them as names of its
  sequence. A definition that calls itself is opened by positivity one
  call at a time (`positive.rs`), which ends by its own stack and not by
  termination.
- Phase 11: the equations a unification leaves are `Offer::left`, in
  order, each with the type of each side; they become the hypotheses of
  the branch once `Equal` is a type, and a branch then binds its fields,
  then its hypotheses. A branch for a constructor that does not fit is
  checked with nothing refined, against the motive at the scrutinee
  (`Offer::dead`): its hypotheses, which contradict, enter there, and so
  does a written `absurd()`. Two `match`es that wait are compared as
  before, and two sequences stopped at one statement by the names bound
  before it and what the sequence reads of its scope
  (`convert.rs`, `compare_matches`). Deletion asks conversion, so what
  conversion gains for propositions the unification gains with it.
- Phase 12: a constructor is looked up by its name among those of its
  type (`rows.rs`, `arms`; `expression.rs`, `construct`): what a module
  does not export is left out there.
- Phase 13: a closed `Natural` is `.Zero` or `.Successor` to the
  unification where `unify_step` reads the two sides, and to the rows
  where a pattern names a constructor.
- Phase 16: a `match` or a binding with `else` that changes an outside
  local is one more thing bound in front (`front::named`), and the value
  the branches agree on is a join the count has no place for yet.
- Phase 22: a `match` on an address is a scrutinee of another kind
  for `rows.rs`, `kind`, and is refused by positivity where it stands
  under a type of the block.
- Phase 27: a `type` needs a tag by `Check::needs_tag`
  (`matching.rs`), and a `match` that has a default branch says which
  constructors have a branch of their own. A statement that takes a
  value apart is a jump on the tag with the rest of the block as one
  target.
- The library's formers that are not positive in an argument of a sort
  (`Trade`, the wand, `Splits`, `Objective`, `Capturable`, `NoMask`)
  have no way to say so: a declared former is positive in each argument
  of a sort (`positive.rs`, `strictly_applied`).
- Not built: a path refined as it stands, which is read as any
  scrutinee that is no name, in the type expected alone; a row reached
  on two paths checked once; the value no row
  takes written as a pattern; LUS2037; a `type` in a block; an
  or-pattern in a binding; a some-type whose former leaves out a
  parameter that has a default; the kernel's own check that the
  parameters a `type` states are the longest run it could state
  (`scratchpad/foundation/README.md`, Open).

What phase 10 leaves to those after it:

- A definition ends by what its block states (`luminus_terms`,
  `Termination`): a list of parameters and ranks, and the position its
  cycle of calls was whole at. A rule that makes a call go down in a new
  way is a new `Measure`, compared in `goes_down` (`luminus_kernel`,
  `termination.rs`), and a new answer of `Check::passed` for what an
  argument is. A driver that walks the body of a definition says so
  (`caller_begins`, `caller_ends`), and the body's function gives the
  parameters.
- A definition unfolds inside its block only after the statement that
  closes its cycle (`Run::whole`), and a call of one whose list names a
  parameter does not unfold on a projection or an application of a
  variable there. A rule that keeps an answer across statements of a
  block forgets it in `Region::forget_answers`: the kernel takes the
  types then the bodies, so its positions go back.
- Phase 16: `unbounded`, what may not end and what holds it (the table of
  Board file `f_tbycm6t13a`, points 5 and 10, whose fixed depth was a
  soundness hole), LUS5003, and "and ends" for what a binder its type
  calls through is given: nothing may fail to end before a `loop` says
  `unbounded`, and `Termination` takes the variant then. A function
  written in a body that calls itself by `self`, and the label of a
  function, which are LUS9003 today: its term is the term of a `loop`,
  and its list is checked by `goes_down` against the binders of that
  term. A measure the checker infers (LUS5005, `values.md`, How it ends)
  is a fuel it writes, so the kernel's rule does not change. LUS5002 is
  of a loop.
- Phase 11: a lemma never unfolds, whatever its list; a proof by
  induction is a lemma that calls itself, and its calls are checked as
  any call. `cast` on a piece is a piece only where it computes to one.
- Phase 12: the prelude's `Accessible` is a `type` whose field is a
  function, and `fuel.below(y, proof)` is a piece of `fuel`
  (`tests/termination/fuel.lus`).
- Phase 12b: two cycles whose statements interleave and that depend one
  way are two blocks in the wrong order (`README.md`, Open).

What phase 11 leaves to those after it:

- A name the rules know is stated by its block and checked by shape
  (`luminus_terms`, `Known`; `luminus_kernel`, `known.rs`): `Unit`,
  `Empty`, `Equal`, `Equivalent`, `Quotient`, `Objective`. A rule that
  reads another name adds a variant and a shape. Phase 12: the
  elaborator states a top-level declaration by its name in any file
  (`definition.rs`, `state_known`), which becomes "declared in the
  prelude"; the prelude declares `Equivalent` before `Quotient`.
- Whether two values convert as proofs or as tokens is `Check::single`
  on a value and `TypeClass::single` on a type (`convert.rs`,
  `class.rs`); a member states whether it gives a proof
  (`Read::gives_proof`), and such a definition never unfolds. Phase 24
  reads these for which tokens convert, and phase 27 for what is erased:
  neither adds a rule.
- A `cast` is a neutral whose head is the cast, opened by `cast_step`
  (`cast.rs`), and a `match` on a proof by `match_step`
  (`proposition.rs`). Both compare, so only `Check::weak_head` and
  conversion open them; `State::weak_head` does not. A rule that reads
  the head of a value goes through `Check::weak_head`.
- An `Equal` stays its former as a value. A rule that needs what it
  stands for asks `Check::row` (`equality.rs`); the rules of a call, a
  function, a tuple and a field get it through `telescope` and `record`.
  Phase 13 adds the rows of `FixedInteger`, floats, addresses and arrays
  there, and the arithmetic of conversion beside `compare_heads`.
- The decisions of block 4 give a proof to an unknown where
  `settle` (`luminus_elaborator`, `unify.rs`) calls `hypothesis`: a
  decided goal is one more answer at that stage. A type written under
  binders that close before their statement ends is answered by
  `settle_hypotheses` while they stand.
- A comparison that reads shapes and no level runs inside
  `Check::levels_aside`: the shape of a known name, the sides of the
  equality of a `cast`, a type a row gives.
- Phase 11a: the rules of computation. `Computes` is one more known
  name, a rule fires in `compare_heads` where two values differ, and
  LUS2051 is asked where the lemma is declared.
- Phase 12b: the route of `scratchpad/foundation/README.md` for a cast
  on a constructor of a type with an index.

What phase 11b leaves to those after it:

- A branch binds its fields, then its hypotheses, and the term states
  the type of each hypothesis (`luminus_terms`, `BranchForm::hypotheses`;
  a `Take` statement the same). Whoever walks a branch walks
  `BranchForm::parts` and `SequenceStatement::stated`, and whoever enters
  one gives values for the fields alone: `State::under_names` adds a new
  variable for each hypothesis. A rule that gives a branch a new kind of
  fact binds it there, in `bind_hypotheses` (`matching.rs`).
- Phase 12: a hypothesis is the `Equal` the file declares
  (`expression.rs`, `named_in_file`), which becomes the prelude's; the
  seven programs of `tests/` that declare `Equal` only for this then
  import it. A branch with an equation left where no `Equal` is declared
  is LUS1004.
- Phases 17 and 19: a decided proof of an equation enters where
  `equation_in_scope` looks (`expression.rs`), for the cast at equal
  types, and where `respected` looks (`rows.rs`), for a `match` on a
  quotient; a hypothesis of a branch is a variable of the scope with no
  name, found by the stage that exists.
- A walk that nests once for each level of a term keeps each form in a
  function of its own, never inlined, since a frame holds the locals of
  every arm in a build that is not optimized: a new form is a new
  function beside `infer_application`.
- Phase 12b: the list of `scratchpad/foundation/README.md` under "What
  phase 11b left", and the two arguments above it that nothing proves.
- What a member with no body gives is a head nothing opens
  (`Head::Member`): phase 14 gives a key and a function the checker runs
  their equations there, and phase 22 an address.
- A statement that opens a record is given the type expected of its
  sequence (`open_statement`), which rule 4 reads; a driver that has none
  passes none, and a proof with a field of data is then not opened.

What phase 11a leaves to those after it:

- A stuck call is read by a rule of computation wherever the head of a
  value is read (`Check::weak_head`) and where conversion opens it
  (`luminus_kernel`, `computation.rs`). Phases 17 to 19 read a stuck
  call through `Check::weak_head` and add no rule of their own.
- Phase 12: the rules in force for a block are `Names::rules`
  (`luminus_elaborator`), those of the lemmas of the blocks before it
  in the order of the blocks of its file. How the rules of a module
  imported add to them, and where a definition of another module stands
  in the order of the path order (`definition.rs`, `precedence`), are
  that phase's; `Computes` is stated by its name in any file
  (`state_known`), which becomes "declared in the prelude".
- Phase 13: a literal in a left side is a new `Key` (`rules.rs`), and
  a closed `Natural` is `.Zero` or `.Successor` where `symbol_of`
  (`computation.rs`) says which member a value is written with; the
  unifier of two left sides (`rule_stands.rs`, `unify`) meets a literal
  against `.Successor` there too. An operator in a left side is the
  call it stands for.
- Phase 31: a block is given the rules of exactly the blocks before it
  in the file; the snapshot is a value (`Rules`), so blocks elaborated
  at the same time share it with no lock. `Part::Rules` is told for
  each head whose rules a comparison asked: a record of a block holds
  for the rules on those heads.
- The list of `scratchpad/foundation/README.md` under "What phase 11a
  left".

What phase 12 leaves to those after it:

- A file that is checked is a `Module` (`luminus_elaborator`,
  `names.rs`), frozen, and a module is never a term: a path is resolved
  where it is written (`resolve.rs`). A phase that needs a name of
  another module reads it through `Module::field`, which is where
  LUS1005 and what the block depended on are, and one that needs a name
  the checker writes itself, as `Equal`, asks `known_name`
  (`expression.rs`), which finds the prelude's whatever the file binds.
- Every program of `tests/` has the root `std` at `tests/std`
  (`tests/CLAUDE.md`). A phase that reads more of the library adds to
  `tests/std/prelude.lus` the declarations its programs need, as
  `library/prelude.lus` writes them, and `tests/std/fixed_integers.lus`
  when it reads that file: it is bare in every file once it exists.
- Phase 13: a name of the library that an operator or a literal stands
  for is looked up in the bare modules (`Names`, `Header::bare`), as
  `known_name` does, and is LUS1004 naming the form where the run has
  none. `Natural`, `Accessible` and the names phase 13 teaches the
  rules are stated where the prelude declares them (`definition.rs`,
  `state_known`, which reads `Header::knows`).
- A pattern as a binder of a lambda is LUS9003 today. The phase that
  reads it goes through `rows.rs`, `opens`, which holds the lookup of
  visibility, so it adds no check of its own, and adds the program
  `tests/modules/visibility` lacks for it.
- Phase 22: a file that writes a step of Cells and paths reaches
  `std.memory`. The scan (`blocks.rs`, `reaches`) says the paths
  written; it is to say such a step too, and `sources.rs` to add the
  edge as it adds those of the bare modules.
- Phase 24: the search builds and opens a value only where
  `Elaboration::may_write` lets the constructor be written, which is
  the whole of what keeps a private constructor private
  (`compiler/architecture.md`, Modules). A field path that takes a
  field used once through a private constructor is LUS4022 already
  (`expression.rs`, `taken_out`), and so is one whose class is not
  known, as a field of a type parameter: the search's own rule is to
  say whether that last one is refused.
- Phase 31: `check` takes the modules a height at a time and starts its
  threads once for each height, so a chain of modules costs a start of
  threads for each link: a queue of the modules whose imports are done
  takes its place. `Elaborated::names_read` and `reads` say what a
  block depended on outside its file, and `check` drops both. A
  `Module` holds its place in the order of the run (`Header::position`),
  which the path order of LUS2051 compares: a record kept for another
  run needs the order of two modules, by height and path, and not that
  number. A checked module is not shared between the programs of the
  test run, which each check `tests/std` again.
- Phase 33: a run has no root unless `--root` gives one, the library
  included. An error of a root stands in a file of the report named
  `<roots>`, whose text is the roots as given. `std.target` is not
  written.
- A definition is not printed behind its module, and the three close
  names of LUS1004 are the only names an error computes: both wait for
  a term in a message.
- The list of `scratchpad/foundation/README.md` under "What phase 12
  left".

What phase 12a leaves to those after it:

- Evaluation is a machine (`luminus_kernel`, `evaluate.rs`). A rule
  that computes a new form adds a case to `enter`, and where the form
  waits for a value, a variant of `Pending` with its case in `resume`:
  it never calls `evaluate` or `force` from inside the machine. What
  waits and what a neutral eliminates are one thing: a variant that
  can meet a value which waits has an `Elimination`.
- A walk that nests calls `Check::nested` once in each cycle of its
  recursion, and a walk of plain data loops over a stack of its own. A
  structure that holds others of its kind by `Arc`, in a chain as long
  as a program, drops them in a loop (`Block`, `Module`, the tree of
  the rules). A check is made on any thread, with a megabyte of stack
  below it.
- Phase 13: a list or a numeral written as nested constructors costs a
  frame of the thread a level in both drivers and in quote, since the
  rule of a call has work after its last argument: it closes where the
  argument stands for the count, finds the result type under it and
  the verdict of the call, and the elaborator writes the node. A
  literal of n parts as one node is the loop.
- A walk that waits on an unknown is still kept by hand (`walk.rs`);
  the growing stack does not save one.
- Phase 31: no thread of a run is sized. A check that nests past a
  megabyte starts threads of its own, parked while not in use and
  ended with the check.
- Phase 33: `Limits::stack` and `Limits::steps` have no option of the
  command.

What phase 12b leaves to those after it:

- A block of a file is a strongly connected part of what its statements
  mention (`luminus_elaborator`, `blocks.rs`), and a block stands where
  it and all it mentions are written. A statement between a declaration
  and its definition that the cycle does not mention back is a block of
  its own after the cycle. Whatever reads "the blocks before" reads that
  order: the rules of computation in force, a record of a block.
- The class of a `type` of the block in work that lacks constructors is
  not final (`Run::former_whole`). A rule that reads a class asks
  nothing more: a class so found is not kept, what a rule owes of it is
  asked when the block ends (`Check::settle_owed`), and the kind of a
  function type found from it is asked again then (`kinds_owed`). A
  block is written again under what it found for two reasons, each a
  variant of `Again` (`definition.rs`): a new one is a third.
- A function with no `->` is written with the prelude's `Unit` for
  result and the kind that runs, stated; the kernel reads the kind a
  term holds as stated. A block with no value is the value of the type
  expected with every entry left out (`expression.rs`, `block_value`,
  `Which::Only`). A form that gives nothing gives a `Unit`.
- The default branch of a `match` is given the scrutinee back
  (`count.rs`, `GivenBack`), and rule 5 asks each constructor it stood
  for at the replay (`matching.rs`, `fitting`). A sequence that opens a
  proof with a field of data owes that it gives a proof, where its type
  is not known yet (`Check::gives_a_proof`). A part walked before the
  rule that says where it stands is walked inside `Check::apart` and
  placed by `Check::stands`.
- A declared member states the mark its declaration writes
  (`Declaration::External`). `Check::defaults_no_call_finds` is where
  LUS2053 asks whether a stage answers for a type: phases 14, 15 and 24
  add a key, a trait the table fills and what the search finds.
- The hypotheses of the scope are kept by the head of their type
  (`unify.rs`, `Hypotheses`). Phases 17 and 19 give a decided proof
  where `hypothesis` looks; a name the rules come to know whose type
  converts with a type of another head is kept where every question
  looks, as `Equal` is (`head_of`).
- Phase 12c: a kind derived where it is read and kept by the value of
  the function type, in place of a field of the term, which is what a
  kind left to be found in a block asks and what would write a block
  once; a rule of computation read at one choice of levels and a rule
  only the kernel's driver reads, which go with where sites live and
  with the three typings; a value used after the rollback of its
  checkpoint; the variables a quote gives a sort for a type.
- Phase 16: a function that is code of the function around it and never
  a value, the body of a `loop` and of a row of a `match` that several
  leaves take, with what it asks of the count and of the elaborator
  (`scratchpad/foundation/README.md`, Open); the statement reserved in
  front that it needs, which a part that waited and then gives a new
  value and a `type` in a block need too; an or-pattern in a binding
  with `else`.
- Phase 19: the hypotheses of the default branch, one for each
  constructor that has a branch of its own, and the fact of a row
  written from them.
- Phases 21 and 25: a former of the library that reads a property of a
  type is positive in no argument where the rules know it
  (`positive.rs`, as `Objective` is).
- Phase 23: a path refined as it stands. A statement that opens a
  variable defines it as its constructor over the names, which are then
  variables (`README.md`, Open).
- Phase 33: a term written in a message, with `luminus dump core`.
- Still open, with no phase: a `type` that holds itself at other value
  arguments; the cast on a constructor of a `type` with an index; a
  parameter with a default that the result of a constructor leaves out.

What phase 12c leaves to those after it:

- A term of a frozen block is a structure and where its sites start
  (`luminus_terms`, `share.rs`), and a builder's term has its start at
  zero. Whoever reads terms goes through `Read` and sees no difference.
  A new form says in `share.rs` which of its words are children and
  the number of the offset of each, and `Store::form` reads them back.
  `Term::structure` is one for two terms that differ only by their
  sites: block 7 keys by it a question that reads no level, and phase
  31 writes a block to disk as its words, which two builders that
  wrote the same block freeze to alike.
- A block is typed twice: by the walk that writes it and by the kernel.
  `Kernel::admit` takes the block before it is shared, with who finds
  the ranks of its levels (`LeastRanks`), and gives it back shared,
  stating its levels (`Shown`). The kernel's walk derives the facts
  (`facts.rs`); the ranks are the evidence, checked by `check_table`.
  A rule that needs a fact about levels asks as before
  (`levels_at_most`, `levels_equal`) and adds nothing here. Another way
  of finding ranks is another `Ranks`.
- Phase 31: there is no thread of the kernel. A block is elaborated and
  admitted as one piece of work, on one thread, since the blocks after
  it read what the kernel's walk kept; the kernels of the threads share
  the set of blocks admitted (`Kernel::beside`). A record of a block
  taken in place of its elaboration holds what the block states of its
  levels and the kernel's verdict, each kept by what was read.
- What the kernel cannot derive is stated to it, and the rules of
  computation in force are of that kind: they depend on where the block
  stands in its file. So a block still states each rule its elaboration
  read, at one mention, and a rule that only the kernel's walk reads is
  a refusal (LUS7001); none was found. A rule read at two choices of
  levels needs a mention for each reading, told to the kernel by the
  place of the reading and not by the lemma.
- The type of a sort the walk writes is the sort one level up
  (`expression.rs`, `sort`, through `Check::type_of_sort`), so a type
  written back from it has its own site. `Value::sort` is for a place
  where no term gives a level, as the type of an unknown.
- A rule that reads only whether a type is in the program and whether
  it is used once asks `Check::counted_class` (`class.rs`): the whole
  class of a function type costs its nesting.
- Conversion opens a value that waits through a spine to its weak head
  (`convert.rs`, `opened_side`), and keeps that nothing opens a neutral
  until `Region::settled` changes (`Region::stuck`). A new rule that
  opens a neutral by comparing, as a cast does, is asked in `opened`
  and in `Check::weak_head` before the neutral is kept as waiting.
  Whatever lets a value that waited go on counts in `settled`: a
  refinement does, and `Run::solved` for an unknown. Phase 14 gives a
  key and a function the checker runs their equations at
  `Head::Member`, and phases 17 to 19 a decided proof: each either
  opens through those two places or counts there.
- What a check holds follows what is reachable (`luminus_kernel`,
  `collect.rs`; `compiler/architecture.md`, Space). A run of the
  machine drops what it made and nothing reaches, and what is older
  than the run never moves. Whoever adds a kind of node to the region,
  an answer the machine keeps during a run, or a place a run holds a
  value between two turns, shows it to the collection: the kernel's
  guide lists the three, a build with assertions checks them after each
  marking, and the tests run every program again with a collection at
  every turn. A cell of an older value is written only through
  `Region::unfold`, `force`, `solve` and `give`.
- The cell of a neutral holds its weak head once an opening ended at a
  value that is no neutral, and the steps between are kept nowhere. A
  rule that wants one step asks `State::stepped`. A rule that opens a
  neutral by comparing writes its cell with `unfold_compared`. A
  definition mentioned under one reading is one neutral
  (`Region::mentions`): phase 14 gives a key and a function the checker
  runs their equations at `Head::Member`, and what it keeps for them is
  kept the same way.
- Phase 13: a number in binary removes the chain of constructors a
  check holds for a numeral, which is most of what a recursion leaves
  (about 200 bytes a unit); the depth of a recursion that is no tail
  call is still held while it runs.
- Phase 31: `Limits::space` bounds the bytes of one check, asked after
  a collection, so the memory of a run is that bound times its threads.
  What a file holds outside its checks is about 2.5 KB a block (a chain
  of 100,000 definitions holds 200 MB before any is computed), not
  profiled.
- The kind of a function type belongs to the type where it is written
  and the term is its one place (`compiler/architecture.md`, Classes
  and the count of uses). Where it is not found yet an unknown stands
  for it in the builder (`luminus_terms`, `Kinded`), and a rule reads
  it through `Check::kind_read`, which waits, or leans where the kind
  is the least so far. A new rule that branches on a kind reads it so;
  a driver asks `Check::kind_waits` before such a rule and keeps its
  step.
- Phase 16: a call through a function type whose kind reads a `type`
  declared ahead leans on the least kind, and the block is written
  again where it rose (`README.md`, Open). A walk kept across
  statements, on the statement reserved in front, makes it wait in its
  place, as it does for a call of a member found to be an action.
- Still open: conversion as a work list, for a value nested through a
  field that is not its last; the variables a quote gives a sort for a
  type; a value used after the rollback of its checkpoint; a cycle of
  a `type` declared ahead and two functions that the kernel refuses as
  `Undeclared` (`README.md`, Open).
- Left as they are, by what was counted on `tests/` and the families of
  `elaborator.rs`: an answer dropped at a member or at the end of a
  refinement and found again by the same key (7% of the types found, 4%
  of the classes, 0.03% of the pairs found equal; a reuse across
  branches needs a key by shape, which is block 7's); what an `Equal`
  stands for (32 of 204 openings repeat); what a rule reads a call as
  (5 of 158); a block nested in blocks, which is linear (26 ms for
  2,000). The block elaborated a second time for actions waits for the
  statement reserved in front (phase 16).

What phase 13 leaves to those after it:

- A number, a closed number more than a term and a list are each one
  node of the term that states its type, and one kind of value, the
  literal (`luminus_kernel`, `numbers.rs`). A new literal is a variant
  of `LiteralNode`, with its fields shown to the collection (`each`)
  and its reading as a constructor in `constructor_parts`. A new
  function computed in binary is a variant of `Computed`
  (`luminus_terms`), its equations in `stated_computed` (`known.rs`),
  its step in `operate`, and its name in `state_known`
  (`luminus_elaborator`, `definition.rs`). The kernel trusts the
  routines of `luminus_structures::natural` and nothing of the library.
- Phase 14: `constant` is all that LUS9003 still says of
  `library/prelude.lus` (9 statements of 258) and of
  `library/fixed_integers.lus` (51 of 105). An operator of the machine
  is already the call of its external, found by name (`operators.rs`,
  `named`, `related`) and written by `call_written`, its keys binders
  the call leaves out: `tests/operators/machine` declares them with
  plain binders in a `std` of its own, which goes when the keys are
  read. The value of an integer of a fixed type holds a sign and a
  magnitude and no width, which is in its type: an external computed on
  literals reads the magnitude where `number_of_word` does, and the
  width from the keys of the call. A float literal is `from_bits` of
  `floats.lus` at its bits, which has a key; a literal at a key is not
  read.
- Phase 15: the rows of `related` that an instance answers, `<` and
  `<=` in a proposition, are asked of the table of instances there;
  `minimum` and `maximum` are two more rows.
- Phase 17: what an operator owes is a binder its call leaves out, so
  it is an unknown of role `Binder` at the end of its statement, filled
  today by a hypothesis in scope or by the one value of its type, asked
  under the refinement the unknown was made under (`unify.rs`,
  `settle`). 34 statements of the two files stop at a `_` or a proof
  left out. `!=` deciding two numbers goes through `decide_not`, and
  the functions that decide an equality of numbers need those holes.
  `arithmetic.rs` reads a value as a linear form over atoms compared by
  conversion.
- Phases 22 and 23: a string, a part, `.Uninitialized`, an array and a
  vector are values of `memory.lus`, and the rows of `Equal` for
  floats, addresses and arrays stand with them. An array is one more
  case of `Check::list`, whose node holds its type already. A list
  written in the left side of a rule is no pattern yet (`rules.rs`).
- What a block reads that no term of it mentions is stated among its
  rules (`Block::rules`): the lemma of a rule of computation, and the
  member that reads the number of an integer of a fixed type
  (`Run::number_read`). A rule that needs a member declared after the
  type it reads states it the same way.
- A recursion that conversion opens a call at a time leaves the
  argument of each call until its check ends, which was a few words a
  call and is now the bits of a number: halving two to the power 4,000
  down to one holds more than a megabyte. Conversion that goes to the
  weak head where the other side is no neutral would run it as one run
  of the machine, which collects.
- A decimal numeral is read in the square of its digits
  (`luminus_structures`, `natural.rs`): a million digits is seconds.
- Found in the library and older than this phase: the kernel refuses
  (LUS7001, `FunctionUnexpected`) a function given for a field whose
  type calls an earlier field left to its default, as
  `Addition(Natural) = .(sum = function (a, b) { a })`, and one
  definition with `FieldCount` (`representation_without_array_is_filled`);
  `self()` with every argument left out is LUS5001 (5 statements).

What the test of meetings leaves to those after it:

- Phase 14: a field read of a call whose body stops at a statement that
  takes a value apart, on a value that waits, is a fault of the compiler
  (`tests/meetings/waiting_statement.lus`): the refusal is raised where
  the elaborator asks whether what stands before the dot is a type
  (`expression.rs`, `stands_for_a_type`), and a `match` that waits in
  the same place stands. A
  function that calls itself with an argument whose call leaves binders
  out, in a branch of a `match`, is written with a hypothesis on its
  first branch that the kernel does not find
  (`tests/meetings/recursion_through_unknowns.lus`, the second defect
  phase 13 left): with the binders written it stands. An operator of the
  machine in a block or a branch at the top level is accepted and
  nothing computes it, where the same operator written as the value is
  LUS2016: what the top level computes is yours.
- Phase 16: a call that leaves types out, given a lambda whose walk
  waits on them, as the value of a statement that names it
  (`meeting = both(function (g, taken) { g(taken) }, eat, resource);`,
  `tests/elaboration/order.lus`, `in_time`) is a term the kernel
  refuses (LUS7001, Mismatch). As the value of a body it stands. It is
  of the kind phase 12b named for the statement reserved in front: a
  part that waited and then gives a new value.
- Phase 16: a block that names in front a call of a member of the
  cycle in work, not decided yet to be an action, and stands as an
  entry of a tuple, is refused by the kernel (LUS7001,
  NewValueInsideExpression). A sequence says that it holds a new value
  only for a call known to be none (`Writing::holds_new_value`); the
  members a call leans on are not said again. Every pair of rewrites
  over every program shows it and the sample does not:
  `cargo test -p luminus_cli --test meetings -- actions/definitions
  pairs=all` (`odd`, under `bound-local` then `tuple-field`).
- A function written with its whole signature for a field whose type
  calls an earlier field left to its default is LUS2001 where a lambda
  stands: the signature is compared before the default is filled.
- A rewrite states what it expects of the program it gives
  (`Rewrite::expects`): today always what the program gave. A rewrite
  that breaks the meaning and must be refused with a given code is one
  more `Expectation`, read where `compare` reads this one, and no other
  harness.
- Each check of a program checks `tests/std` again, about ten
  milliseconds: the whole of the pairs over every program is minutes for
  that reason. A module checked once and stood beside (`Kernel::beside`,
  a frozen `Module`) needs the number of a file not to be the place of
  its module in a run, which is phase 31's.

What phase 14 leaves to those after it:

- A key, a constant of a sequence and the value of a top-level
  definition of class `free` are what the checker computes: a constant
  standing of the count's log, a closed bit on each slot of the replay,
  and the normal form read at the replay (`luminus_kernel`,
  `constant.rs`; `compiler/architecture.md`, Constants and keys). A new
  way to bind a local says whether it is closed in the one `match` of
  the replay's `Bind` (`Origin`, `Holding`). A new place the checker
  computes enters `enter_constant` and gives `constant_ends`.
- Phase 15: an instance is a key, `order: constant Order(T) = _`; the
  table fills it at the stage of the end of a statement, and it is
  called through. `Less` given where a function of two values is
  expected waits on it: 5 statements of the two library files
  (`prelude.lus` 1700, 1710, 1807; `fixed_integers.lus` 984, 998).
- Phase 16: a function a block binds by name with a key is
  `KeyOutOfPlace` today, since only the whole value of a definition may
  have one: it is lifted to a member of its own first. LUS2034, a
  constant written on a path the checker does not decide.
- Phase 17: what an operator owes on two values that are not closed
  (`fixed_integers.lus` 807); a decision of the fixed integers on
  literals (`3 < 4` is `.Yes`), a checked form and an equation read
  through `pattern` at a signed type stay stuck (`equation.rs` reads a
  result and its equation only).
- Phases 22 and 23: a function the checker runs, `-> constant U`, is
  LUS9003 (only `memory.lus` writes one), with the checker's memory,
  LUS2035, `memory.static` and `.pointer` of a constant.
- Phase 27: a copy is keyed by the member and the value forms of its
  keys and `Type` binders (`compiler/architecture.md`); a constant stuck
  at a key of its definition is computed at each copy, LUS2029 there;
  LUS6004, an instance binder that grows around a cycle. Not refused
  yet: a function type with a key or a `Type` binder given a value in
  the program (LUS2018), and a `Type` binder on a lambda that runs.
- Phases 31 and 32: the record of a computed constant is keyed by the
  structure of its closed term.

What phase 16 leaves to those after it:

- A function the code around it calls, a `loop`, a function written in
  a body that calls itself, is a join point (`luminus_kernel`,
  `join.rs`): one statement of a sequence, its function under its own
  name, its list over its own binders or `unbounded`. A new use of a
  body bound once and jumped to binds one, as `loops.rs` does
  (`join_in`, `recursive_join`); a statement whose body is the rest of
  its sequence, a label in a flat sequence, is a fifth kind of statement
  read by the same head, whose cursor then names where the sequence
  goes on (`Head::Join`).
- Phase 16b built, besides: a part made in one context of `Check` is
  used only there (a part and a `Subject` are not `Send`, and a rule's
  closure is; the doors a part crosses a closure by are `Walked` and
  listed in `structure.rs`; a statement's terms are taken where its
  sequence says it stands); the label, the code after a part that jumps
  out of itself, as a join point whose body is the rest of its
  sequence; LUS5006 for such a part inside an expression; one verdict a
  sequence joins over what it binds in front (`Holds`); a `match` on a
  value out of the program where nothing keeps its value, refused where
  its branches run; a loop that keeps the marks of what it carries and
  never comes back where it has no exit. A new form whose value a later
  rule takes from outside the rule's closure passes a `Walked`, and is
  listed with why. A part that jumps out of itself and is no end is the
  whole value of its statement: a statement form that takes a value
  some other way (a pattern) joins `loops::label` where it walks it.
- Phase 16c built: one rule compares a part with the type asked, and
  the run says what it does at an unknown (`Run::comparison_stuck`);
  `Rebinding`, the one writer of a join point's types over its own
  binders; the statement reserved in front (`Check::reserve`,
  `settle_reserved`), whose value is an unknown, for a call or a `match`
  whose walk waits; a row of a `match` reached on several paths, counted
  exactly by a walk of the tree that writes nothing (`Check::probe`) and
  bound as a join point, termination reading a binder of a join point
  its function never calls as the least of what its calls gave; an
  or-pattern in a binding with `else`, a label whose body is the rest of
  the block; LUS2034 (`UndecidedPath`); a function with a key and a
  `type` a block binds, members written over the locals they mention
  (`luminus_elaborator`, `local.rs`); the four lines of `waits.txt`. A
  new member a block binds by name goes through `local::over_locals`.
- Phase 16d, the fourth session of this phase, owes:
  - First, two shapes part C fixed only where they appeared: a binder
    entered in the scope twice (a constant rebound after a part entered
    it, which the kernel answered as Mismatch), and an error path that
    left binders open in the writer (seen as a panic). Each is a state a
    function must remember: find every place that can write it, and make
    the wrong state one that cannot be written, or say in the report why
    no such change fits.
  - What may not end, followed through a record (`syntax.md`, May not
    end, In a record). Today a mention of what may not end anywhere makes
    the definition in work one (`typing.rs`, the rule of a mention;
    `termination.rs`, `may_not_end`), so `make(x).size` where code must
    end is LUS5003. The design: `Termination` states, beside its bit,
    the field paths where the definition's value or its result holds
    what may not end (a path of any depth: the earlier compiler's fixed
    depth was the hole). The kernel marks the positions that hold, as
    `at_value_of_definition` marks the whole value (the value of a
    definition, a function's result, a field of a constructor or a tuple
    in such a position, a branch and the result of a sequence there); a
    mention there adds its path in place of setting the bit, and the
    admission checks every path logged is stated (stating more only
    refuses more, so no rank is needed). A projection of a stated path
    of a call of such a definition is a mention; a field whose declared
    type is a function that takes or gives a value used once counts for
    none of this, read off the constructor where it is asked.
  - The block written again for actions and for kinds, as a wait to the
    end of the block: a binding of a call of a member not decided yet is
    reserved, its value an unknown decided when the block ends, and a
    kind that reads a `type` lacking constructors waits on its unknown;
    the statements whose work waits on those stay open to the end of the
    block, and `Answer::Again` goes. A verdict that leans on a statement
    reserved and not settled, as on a member not decided yet, closes
    `late` in `tests/elaboration/order.lus` (LUS2002 today): the call a
    function is given to read what the function runs before a part of
    its body settled.
  - A row a binding with `else` reaches on several paths is written at
    each leaf (`rows.rs`, `statements` and `sides_with_exits` share no
    body); the join point of `match_rows` serves it once the block's
    sequence is at hand there.
  - The oracle owes a mutant for `UndecidedPath`: no operator makes a
    statement or a binder a constant.
- Phase 17: an inferred measure (LUS5005, `values.md`, How it ends) is
  a fuel the checker writes, whose calls owe `m' < m`, a decided hole;
  until then a loop with no list and no fuel is LUS5005 with its ways
  out.
- Phase 24: a token a loop carries keeps its type at the entry; where a
  call or an exit gives it another, the rounds that open parts and the
  choice of the token that comes back are the search's. A carried
  value taken on an exit is the same question.
- Phases 22 and 23: a write through a field, an index or an address,
  and a local with an address a loop writes (LUS9003 today).
- Phase 27: a call of a join point that is no jump, where nothing runs
  or in local recursion, compiles as a call; LUS5002 is the source's
  rule and the kernel checks nothing of it.
- What is read after a part that writes, and the opacity of a join
  point while its sequence is typed: `README.md`, Open.

What the round on one answer for each question leaves:

- The elaborator's refusals that name a rule are not checked against the
  kernel. A disagreement where the elaborator accepts what the kernel
  refuses is LUS7001 and a test sees it; one where the elaborator
  refuses what the kernel would accept is seen only by a program written
  for it (LUS2030 for a name bound in front was one). The net that
  closes it runs the kernel on each block the elaborator refuses with a
  fault of a rule, and fails where the kernel accepts it. It waits
  because the elaborator does not freeze a block that has an error:
  freezing one, with each part that failed written as what the source
  gave, is the larger change it needs.
### Block 2: the whole theory

5. Done. Bindings and sequences. A block of statements as one form of many
   bindings, walked by a loop in the elaborator, the kernel, quote and
   freeze; bindings by pattern; projections; a `type` of one constructor
   as a record, and tuple types; the exact grouping of statements into
   blocks; a call of a function written in place. `syntax.md`: Blocks,
   Definitions, Tuple types; `theory.md`: eta.
6. Done. Classes, marks and the count of uses. `theory.md`: Classes, Where marks
   are written, Rules; `tokens.md`: Private constructors, Copyable data,
   Returning a token with a result, Lambdas.
7. Done. The rule of a call in full: implicit binders, defaults, entries by name
   and by position, holes left to be decided, an unknown read outside the
   environment of its scope, and a walk that waits on an unknown.
   `syntax.md`: Application, Functions.
7a. Done. Actions, the rest of rule 6 of `theory.md`: a definition that is an
   action by what its body mentions, found over a whole cycle; a call
   through a function value not known, bound in front of its statement,
   and the two cases where it is a term. The clause on a local with an
   address is phase 22's.
8. Done. Universe levels: sites and paths, the facts the elaborator's run
   records and the kernel's run checks, cycles by block, variance.
   `theory.md`: Universes; `levels.md` beside this file.
9. Done. Inductive types and `match` in full: parameters, indices, positivity,
   some-types, nested patterns, refinement, the scrutinee bound by a
   branch, branches under a contradiction. `syntax.md`: Inductive types,
   `match`.
10. Done. Termination: recursion, `self`, measures, `unbounded`, and when a
    member declared ahead unfolds inside its own cycle. `syntax.md`:
    Termination.
11. Done, with phase 11b. The rest of conversion and equality: propositions, lemmas, tokens,
    `cast` and `ap`, quotients, two `match`es that wait. `theory.md`:
    Conversion and equality; `proofs.md`: Equal types, The classical
    module.
11b. Done. What phase 11 planned and did not build, listed in its "What phase
    11 leaves" and in the open list of `README.md`: the hypotheses of a
    branch bound as locals; a `match` on a quotient that gives data; the
    cast inserted where two types are equal by a proof; the `Equal` field
    of a tuple that makes its own type; the rows at a sort; a program for
    the classical module; a `match` written as a cast with its branch
    refined; eta for a stuck cast between function types; a row kept once
    found; and which frame of the rules grew the stack a level takes.
12. Done. Modules and visibility: roots, imports, `public`, the order of a run
    by modules, what is not checked, tests of several files. `syntax.md`:
    Modules and visibility; `errors.md`.

11a. Done. The rules of computation: a lemma whose type is a function to
    `Computes(lhs, rhs)` read as a rule where two values differ, the
    matcher, and what LUS2051 asks of it: that it ends, overlaps no other
    rule and joins the definitions. `theory.md`: Rules of computation;
    `values.md`.

12a. Done. Depth that does not follow length. Evaluation as a machine with
    its stack in the heap; every other walk on a stack that grows, with
    a bound in bytes in place of a bound of depth.

12b. Done; what it did not build is named for phases 12c, 16, 19, 23
    and 33 in "What phase 12b leaves". What block 2 left. Each thing a phase of this block reported as
    left out or not built that no later phase is named for, in "What phase
    N leaves" above and in the open list of `README.md`: among them a row
    reached on two paths checked once, a path refined as it stands, a
    catch-all that names a scrutinee used once, a `type` in a block, an
    or-pattern in a binding, the missing value of LUS2014 written as a
    pattern, LUS2037 and LUS2053, a part that waited and then gives a new
    value, the kind of a function type in a field of a `type` being
    declared, a non-regular recursive `type`, two interleaved cycles that
    come out as two blocks in the wrong order, an unmarked `type`
    declared ahead read as possibly used once before its constructors,
    and a wrong proof of a `Computes` by a `match` on `self(m)` reported
    as LUS2024 on the inner `.Reflexivity` where the same proof of an
    `Equal` gives LUS2001 (phase 11a's follow-up), and a path of levels
    deeper than 64 sites refused as malformed, a fixed depth that refuses
    a valid program (phase 12a's follow-up).

12c. Done, in two sessions: the sites beside the structure, a block
    typed twice with the kernel deriving its facts about levels, nested
    function types and two waiting spines in their depth, the space of
    a check following what is reachable, and a kind that waits where it
    is not found yet. The structure block 2 left to rethink. Not a pass of tuning: for
    each point, the question is which architecture and which algorithm
    are plainly the right ones for that subproblem, and the code is
    changed to them. Where most of something repeats, it is to be stored
    or computed once.
    - **Sharing.** A site is a field of a mention, so in a body that
      writes one mention many times 88% to 98% of mention nodes differ
      only by their site (phase 8's count). That much repetition says the
      structure should be held once with the sites beside it, the user's
      "skeleton" (`cache.md`); phase 1 named this as what would reopen its
      choice.
    - **Three typings of a block.** The elaborator's walk, the run of the
      kernel's driver that records the facts about levels (phase 8), and
      the kernel's own: the same work done again. Which design gives the
      kernel what it checks without the kernel making it and without a
      walk that repeats another.
    - **Answers forgotten.** The kernel forgets what it kept at each
      member of a block (phase 10) and at the end of each refinement
      (phase 9), and finds it again. What an answer depends on, so that
      only what a change touches is dropped.
    - **The space of one check**, which grows with the steps of
      evaluation and not with what is still reachable (phase 1).
    - **Conversion of two values that both wait**, opened one step at a
      time, so each level of a spine runs again at each step of the head:
      the square of the depth (phase 12a). Conversion as a work list
      would also make a value nested through a field that is not the
      last cost bytes a level.
    - **Nesting that costs its square.** A function type nested n deep
      and a block nested n deep in blocks cost n squared in time and in
      space (4,000 function types: 13 s and 1 GB), read by phase 12a as
      coming from levels and the lookup of variables, not profiled.
    - **What phase 12a measured**, as the figures to explain and not as
      targets: a chain of a million definitions, each computing on the
      last, 3.7 GB; a function calling itself 2^20 times in a proof,
      2.5 GB, about 2 KB of region a call.
    - **What phases 11b and 12b left here**, each named with its
      function in "What phase 12b leaves": a kind derived where it is
      read (a block is written again for each kind that rises, and a
      function type in a block with a result left to find is refused);
      what an `Equal` stands for and what a rule reads a call as, found
      again at each opening; the block elaborated a second time for
      actions; whether a function type takes a value used once, found
      again at each call; a value used after the rollback of its
      checkpoint; the variables a quote gives a sort for a type; a rule
      only the kernel's driver reads; a rule read at one choice of
      levels.
    - Any other place where the count of what is done shows the same
      thing done many times.

### Block 3: the surface

13. Done. Literals, numbers in binary, fixed integers and operators.
    `values.md`: Literals, Operators.
14. Done. Constants and keys. `values.md`: Constants and keys.
15. Done. Traits and instances. `tokens.md`: Traits and instances.
16. Done in parts A, B and C; part D, what may not end through a record and the wait to the end of a block ("Phase 16d" below), is next. `mutable` and `loop`. `values.md`: `loop`; `syntax.md`: Blocks.

### Block 4: proofs

`luminus_decide`, with the certificates checked in `luminus_kernel`.

17. Decided arithmetic, first part, and how a hole is decided and its
    proof handed to the kernel. `proofs.md`: the opening, Decided
    arithmetic.
18. Decided arithmetic, second part.
19. Decided equality, equal types, no size. `proofs.md`.
20. `Valid` and bytes. `proofs.md`: `Valid`.
21. Depth, `Splits`, `Objective`. `proofs.md`.

### Block 5: memory and tokens

22. Cells and paths, first part: addresses, accesses, reads and writes.
    `memory.md`.
23. Cells and paths, second part: locals with an address, fields, arrays,
    static memory.
24. The search for tokens. `tokens.md`: The search for tokens.
25. The `Effects`, `main`, the target, invariants and atomics.
    `library.md`, `concurrency.md`.
26. The rule of waits, once `language/` states it (to do 2 of
    `README.md`).

### Block 6: the backend

`luminus_backend`, `luminus_cli`.

27. Erasure, monomorphization and layout. `compilation.md`.
28. Code for arm64 and x86-64, and the tests that run and print.
29. The C calling convention, externals and linking.
30. Atomics and threads.

### Block 7: the cache and the command

`luminus_cache`, `luminus_cli`.

31. The order of work of a run and the records a block leaves: design and
    the store. `cache.md` beside this file.
32. Records of costly questions inside a block, and the rule of cost.
33. The whole command: `check`, `build`, `--fix`, warnings, JSON, dumps.

### Block 8: acceptance

Every crate. The compiler over `library/` and `examples/`, the loops of
the library in their new form, the tests of the earlier repository, and
what that shows.
