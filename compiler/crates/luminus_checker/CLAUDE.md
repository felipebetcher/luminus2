# The checker

The source into terms. It searches and proposes: it runs the rules with unknowns over the block it is writing, and that run is the
one check of the block. Each statement ends in the rules, given the
bodies it wrote (`Check::statement_ends`), and the block too: the rules
run every judgment it owes there (`Check::block_ends`), which takes the
check, the checker says what they refused, reading the check that
ended (`Judged`, `Reads`), and the rules freeze and admit it
(`Judged::admit`), or the checker gives it up where it said an error
(`Judged::give_up`): nothing walks it again. It reads the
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

## Modules

What a block is read from, its names, roles and blocks, is the crate
`luminus_names`, below the checker. The modules are filed in folders by
layer, lowest first; a module calls only modules of its folder and of the folders below it (`compiler/architecture.md`, The checker).

### `state/`: the checker's state over one block and its lookups

- `attributes`: the attributes of a top-level statement, read against
  one table of their arguments and places.
- `context`: the parts in work around the walk as a stack of frames for
  each layer that keeps them, of the kinds of that layer (`frames!`):
  the calls whose binders given last stand for variables (`asking/`),
  the fronts, the statements open, the fuels, the calls and the
  lambdas' environments (`tokens/`), and the ends, loops, functions that
  call themselves, labelled `type`s and bodies (`walk/`); each kind
  found in O(1), and every layer's set aside together (`Layer::set_aside`).
- `checker`: the bottom layer, the rules' check and the checker's own
  state side by side (`Checker`: `rules` and `state`), the attempt, the
  scope as a tree, and the walk from one scope to another. The fields
  of the state are private to this folder: the layers above read them
  by a method each and change them by one method each, or through the
  sub-structure that keeps its own invariant (`Logs`, `Cycles`).
- `dependents`: the locals of the scope by the locals their types
  name, entered when first asked for (`Dependents`).
- `layer`: the layers: each folder a struct that holds the one below
  and reaches it by dereference, and marks its own fields; the brackets
  that run code of a layer above, generic over the layer given
  (`Layer`: an attempt, a level that nests, a value computed).
- `kept`: what an answer kept across steps of the walk read, the
  deepest refinement its reading read (`Stamp`), and where it still
  holds; nothing kept is read again where the run takes no shortcut.
- `logs`: what the checker appends over a block, held in one value so
  that an attempt given up drops all of it.
- `operations`: the operations of numbers the language reads by the
  traits of the prelude: what a field of an instance holds (`Held`,
  `HELD`), what an operator stands for (`Operation`, `Relation`), the
  function of each (`FUNCTIONS`), the numbers an operation is at
  (`Domain`) and how the source spells it (`Spelling`), data the walk,
  the search and the printer read.
- `path_index`: what the path to where the search stands used, read
  from an index of the rules' log of its own.
- `resolve`: what a name and a path of the source stand for, and the
  instance the table holds at a slot (`CheckerState::instance`).
- `roles`: who plays each role, the one lookup, `CheckerState::role`, the
  check of a declaration against its role's expected type, and the one
  finder of a call of the member that plays a role (`library_call`),
  read through bindings, rigid or waiting.
- `termination`: which cycles of calls of a block are whole, and the list
  each definition goes down by.
- `unknowns`: the unknowns of the block in work, what waits on each, a
  step that waits naming what its layer keeps by its index
  (`Waits::Walk`, `Waits::Tokens`), and the trail an attempt is given up
  by.

### `report/`: what the checker says

- `blame`: a refusal said as an error, its code, section and message at
  the place blamed, and what LUS2002 says of an unknown nothing fixed.
- `copies`: what stops a copy the block demands, which the rules walk
  where it ends, said at the call that chose its values.
- `printer`: a core term written as the source writes it, resolved where
  the error stands, for messages and `luminus dump core`; and LUS2001,
  both sides of a mismatch. A value of a message is written as it
  computes (`quote_settled` of the rules).
- `usage`: what the classes and the count of uses refuse of a statement,
  as diagnostics.

### `asking/`: the readers and askers of the rules

- `actions`: which definitions of a block are actions, found once for the
  block from the reasons the rules logged, and stated for the rules to
  hold where the block ends.
- `addresses`: an address as a root and its steps (a field of a
  constructor, a cell, a range, a view, a cell at another type, as the
  rules read them), the one place where the search tells
  two addresses apart: two steps by number or by decided arithmetic, the
  same, inside, covering, apart, overlapping or in doubt; and where each
  kind of step is cut and mended.
- `crossing`: an `external` at the C boundary, what does not cross
  (LUS6010, LUS6013, LUS6015), and its symbol kept for the table of the run.
- `function_drivers`: the drivers of a telescope of binders, of a
  function type, of a tuple type and of a function, each of which
  leaves the scope as it found it on every path, so no caller leaves the
  binders it entered open; and the binders of a signature as the source
  writes them, with the holes in the place of their arguments.
- `heads`: the head of a loop, where its entry and its calls meet: a
  part of the type of each value carried with parts is an unknown, at a
  log what the turns add to the index at the entry (`Part::log`), the
  body is walked once, each call is a path that waits (`walk/steps.rs`,
  `Step::Turn`), and once the body is walked each part is decided over
  the paths, kept, following a written variable or opened, and the calls
  are made; a step that cannot wait reads through one door
  (`where_it_stands`), which keeps each part the reading rests on; a
  comparison as it stands is that door (`Checker::converts_as_it_stands`,
  over the rules' three answers, `AsItStands`), and one where a part
  that differs opens is `converts_with_parts_open`; a reading that
  refused for an unknown rested on it (`refusing_where_it_stands`), and
  a rule that rests on what it read of a part is kept for
  by its driver (`kept_where_read`, `asking/parts.rs`); and whether a part is
  the whole (`is_whole`), and
  the readers of a content, of the constructor a content holds or a shell
  keeps, of a cut and of a cut by `Divisible` where a step stands are its
  (`content_value`, `content_constructor`, `kept_constructor`,
  `cut_pieces`, `divided_pieces`).
- `instances`: the table of instances: the slot of a declaration, its
  lookup and the stage that solves an unknown at a slot (`from_table`).
- `layer`: this layer (`Asking`): the heads of the loops, the chain of
  goals the table of instances gave, the hypotheses of the scope, and
  the bindings and comparisons that wait for the end of the block.
- `library`: a member of the library read and applied by its role,
  the types the search writes of them (an array, an equation), and the
  one finder of a call of the member that plays a role
  (`library_call`), read through bindings, rigid or waiting.
- `log_entries`: logs (`#[log(binder = monoid)]`): the one reader of
  the logs of a token's former (`stated`, read by `logs_of` and
  `declares_log`); and the taking off of the start of a log from an
  index (`taken_off`), which the search reads where a type asks entries
  to be found (`answers`), where the step stands, and a meeting where an
  index differs and a loop's head at each call, as it stands.
- `parts`: the one driver of a rule whose premises are parts
  (`luminus_rules`, `parts.rs`): `cast`, `ap`, the address of a field,
  the cut, the mend, a list, an array, a list of cells seen as an
  array, the address of a view and a move of one; a step whose reading
  of a part rests on a part of a loop's head keeps it and is asked
  again.
- `shapes`: the readers that take a value apart by its shape, one for
  each question (the member at its head, the member it is a call of, the
  kind of a type, the neutral it is, a literal), each told where it
  reads: as it stands, or where the step stands, which keeps a part of a
  loop's head the reading rests on (`heads::where_it_stands`); the
  structure test lists who else reads the rules' `shape` (`DECIDERS`).
- `token_requests`: what a request of the search for tokens reads: the
  head of the type asked, whether it is open, whether a token matches
  it, and the address it names.
- `unify`: going on from what conversion left blocked (an unknown
  alone, applied to variables, or inverted, and the pairs asked again),
  the one answer every driver gives a rule that waits (`went_on`,
  `answered`), the askers of the rules' questions that go on from what
  they left blocked (`fit`, `converted`, `applied`, `give_fitted`,
  `tuple_at`, `constructor_fields`, `written_back`), and the
  hypotheses of the scope kept by head (`Hypotheses`).
- `operands`: an operand of a call the checker writes (`Operand`).
- `views`: the view of a type into a number system, an instance of
  `View` the table holds at its former, and the facts the checker makes
  through it: ranges, equations and differences of numbers, and a goal
  `a == b` read as one of numbers.
- `woken`: what woke of this layer, taken up: a comparison or a kind
  asked again (`taken_up`, `drain_since`); a fit is the comparison
  alone, and what it woke is taken up by whoever drains next.

### `search/`: the search for proofs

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
  the goal and the equations write (`search/equality.rs`, `written_calls`), each
  match tried once for its rule and the classes it binds, none made
  where the closure holds its right side already, each condition a part
  of the goal, each instance an equation given to the closure and never
  a hypothesis of the arithmetic, which is told what the closure proves
  of the terms the two share; and the rules of a goal
  (`Gives`), each proving a goal of its head under its conditions
  (`by_rules`), which the driver asks where the decider of the head does
  not prove it.
- `contents`: the deciders of `Full(content)`, which a read asks, of
  `Filled` and of `FilledCells`, by the type then the value, each
  question a part of the goal; and the length of a list that is an
  array.
- `decided`: the decider of a goal of arithmetic.
- `deciders`: the interface every decider answers through, the table of
  deciders by the role of a goal's head, and the one driver: the
  refinement, a function type opened, the proof found as parts and
  written once (`Goal::part`, `Goal::named_part`, a part of function type
  under its binders), the rules of the goal's head, the wait, the
  contradiction, cases and the failure. A failure is built only there
  (`Failure::refuted`), and the driver takes it as one only where nothing
  its reading met waits on an unknown not solved yet; otherwise it
  waits, asked quietly too (`Quietly::Blocked`). A failure keeps what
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
  the equalities of the terms it and the arithmetic share, until
  nothing is new (`Exchange`).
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
  index of the scope (`asking/unify.rs`, `by_root` and `by_term`): the
  arithmetic at its atoms (`of_atoms`), the closure at its nodes in the
  rounds of the rules with a condition (`instances`).
- `valid`: the deciders of `Valid(T, bytes)` and `Kept`.

### `tokens/`: the search for tokens and the stages that fill what a statement left open

- `called`: a call the checker writes over operands (`call_written`),
  the one driver of the rule of a call whose entries are filled
  (`fill_and_call`) and of a tuple so (`fill_and_tuple`), which a tuple
  of the source and the value of a tuple type alike are, an operand of
  the source walked by whoever writes the call (`WalkEntry`); what a call passes for a binder it leaves out
  (`left_out`, `answered_last`); and the value of a type with every
  entry left out (`built`, `constructed`).
- `checked`: the drivers of a part found where a type is asked: the
  rule `checked` (`checked`, `by_rule`), the one place where a part
  meets its type (`met`), by the rule, a list of cells as an array, an
  address viewed or a cast, where a part stands, and the
  one driver of the rule of a call and of a tuple (`driven`), which
  answers each step.
- `fuel`: the fuel of a part whose bodies are in work (`Fuel`), and
  what a call passes for a binder that is a fuel (`at_call`).
- `in_front`: writing in front of the statement in work: a statement
  bound or reserved in front, a local opened in front into names for its
  fields (`opened_local`), the front a body is, and the names of a
  lambda's environment reserved in front.
- `layer`: this layer (`Tokens`): the statements reserved in front and
  the sequences that ended, the accesses thawed, the fuels of the join
  points, what a statement reserved in front gave, the uses of a
  lambda's environment, and the steps of this layer that wait
  (`waiting.rs`, `TokensStep`), which the walk takes up in turn with its
  own.
- `motives`: the one reading of the motive of a `match` off the type
  expected, its scrutinee abstracted where it is no variable
  (`motive_read_off`), which the rows and the search for tokens write
  their `match` with, and the exclusions of a default branch.
- `pieces`: the cut and the mend of an access to a record by field, and
  of a token of another former through its instance of `Shelled`, each
  of a family: the access's, read off the default of `Shell`, or the
  instance's; the mend derives its pieces in the rules' order and asks
  for each by the piece, which names its field (`Piece::field`).
- `proof_casts`: a value cast along the proofs in scope, once the
  unknowns the two types fix beside where they differ are solved, and
  along the proofs a search found (`cast_along`).
- `relation`: how two addresses stand to each other (`relation`,
  `is_at`), a range or a cell by a goal the search proves where it
  stands.
- `stages`: the one driver of the stages that fill what a statement
  left open, each in its order (`Stage`): the search for tokens, the
  value of a type of one value, the table of instances, a hypothesis,
  the decisions of proofs and the default, and again for an unknown a
  stage kept waiting once what it waited on woke (`woken`), taken up by
  the drain of this layer, which leaves a walk to the walk (`drain`).
- `mod.rs`: the search for tokens: the requests of a call and
  the order they are answered in, what a request is and which
  candidates answer it (`request.rs`), the answer by an address
  and the one reader of the tokens at an address, through the class of
  its root (`address.rs`, `at_address`), a request whose address waits on a `match` answered
  under each constructor of its scrutinee, one that is no variable read
  over a variable that stands for it, the tokens each case finds
  taken apart in front by the `match` the program would write on the
  scrutinee (`cases.rs`), the
  mend (`mend.rs`), the cut and the mend of a token
  of another former than `Access` through its instance of `Divisible`,
  and its cut with a shell through its instance of `Shelled`
  (`divided.rs`), the cut of an array by range and by cell through its
  instance of `Sliceable`, the mend of its pieces in order of address
  and a cell forgotten at an index (`sliced.rs`), a cell seen as its
  bytes and back, and a narrower cell, through its instance of
  `Reinterpretable` (`reinterpreted.rs`), the moves of a view
  (`viewed.rs`), a fact thawed (`frozen.rs`), a request whose part the
  deciders cannot compare yet, its moves reserved in front and its token
  claimed until they are written, a request whose type waits claiming
  what it may come to, and the press of a claim where a later request or
  a meeting reads what it takes (`waiting.rs`),
  the moves written, each a call through the instance of a trait of
  `memory.lus` at the token's former (`moves.rs`: `split`, `joined`,
  `forgotten`, `moved_through`), and the errors (`errors.rs`).

### `walk/`: the walk over the source, the top

- `arrays`: a list written where an array is expected.
- `call`: the entries of a call, a constructor, a tuple, a lambda and a
  pattern read against the binders of the callee.
- `casts`: a `match` on a proof written as a `cast` along an `ap`.
- `cells`: a binder with an address, and a value in no place that is
  indexed, as a cell in the frame.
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
  still owed asked once more.
- `environment`: the environment of a lambda (1.15): a binder of the
  type expected whose type is an unknown of a `tracked` sort left open
  when its statement ends, through which the body reads each token of
  the scope around, a name reserved in front at its first use on a path
  whose part is the field (`tokens/waiting.rs`, `TokensStep::Kept`); the type solved to
  the tuple of those tokens where the body ends. A callee declares the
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
- `paths`: the one point where a path leaves a block.
- `places`: a path of the source as one place, a root and its steps,
  read, written and addressed; and which binders have a cell.
- `records`: a write to a field of a local with no address, at any
  depth, and the local used whole after it.
- `refreezing`: a fact thawed frozen again where its statement ends.
- `root_module`: `main` of the root module of a build, its type and
  where it may be named.
- `rows`: the rows of a `match` and of a binding by a pattern, written as
  the one level of constructors the core sees, the driver of the
  rule of each split they write (`split_driven`).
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
- `statements`: a block and its statements, written as one sequence.
- `steps`: a step of the walk that reads a type not known yet, kept by
  the walk (`Walking::keep_postponed`) on the unknown it waits on, the
  one drain that takes up a walk woken, and a step the search for
  tokens kept in turn with them (`drain`, `part_ends`), and what one
  chooses for itself where its statement or its definition ends
  (`Chosen`), walked by the rule of its form, which cannot wait again.
- `tags`: a `match` on an address: the scrutinee is the value in the
  cell read for its tag through the access or the shell at the cell, and
  a catch-all name names the address.
- `tuples`: a tuple type and a tuple value.
- `writes`: a write to a local, a part that writes, the ends of a part
  (`Ends`, `exit`, `hand_on`), and the scope rebound over the binders of
  a loop, written by `Rebinding` (`asking/heads.rs`).

## Across modules

**Unknowns and the end of a statement.** `state/unknowns.rs` holds the unknowns
and what waits on them, `asking/unify.rs` solves them and `tokens/stages.rs` fills what
a statement left open, one stage after another: the value of a type of one value
(never a token, which only the search builds, where no candidate answers
and its constructor is visible: what a value stage may fill is read from
the class of the unknown's type, `ValueOpen`, never from the role it was
made with), the search (`tokens`), which a request whose type waited is
offered once its type is known, as where its statement ended, the table of instances (`operators`), a
hypothesis, and the deciders of goals, which `search/deciders.rs` asks through
one driver, each decider in the module of what it decides (`decided`,
`equality`, `judgment`, `contents`, `valid`, `disjunction`), with a
contradiction and cases (`cases`) asked after any of them. The arithmetic
and the closure read the rules with a condition through one matcher
(`conditional`). A stage
decides an unknown only in the scope it was made in. An attempt takes no step woken and no
unknown left open below its mark (`state/unknowns.rs`, `Floor`). An attempt that is given up takes back the
rules' checkpoint, where the writer stood and every field of the
checker's state an attempt changes, each by its mark: a table changed in
place by its trail (`luminus_structures`, `Trail`), at the cost of what
the attempt changed (`state/checker.rs`, `CheckerState::mark`, which
names each field), a sequence a statement was written in front of by
its own mark (`tokens/in_front.rs`, `take`; the rules'
`Sequence::mark`), a member reserved and declared by no rule with its
place (`give_up`), and a frame pushed before the attempt is refused
where the attempt would pop it (`Context::pop`), so a rule a driver dropped between two steps leaves
nothing open past it and nothing the attempt wrote is read after it. An attempt is a closure (`attempt`, `Tried`): what
it keeps comes out as it is, and of one given up only what is `Leaves`,
a type that holds no value of the region, so nothing the attempt made is
read after it is gone.

**Visibility** is two lookups and nothing else. A name of another module
is read through `Module::field` (`luminus_names`, `names.rs`), which answers LUS1005 for
one that is not `public` and LUS2011 for one the module has not. A
constructor is written through `CheckerState::may_write`: where a value is
built (`walk/constructors.rs`, `constructing`), a branch is written (`walk/rows.rs`,
`arms`) and a pattern opens a record (`walk/rows.rs`, `opens`). A field path
reads through any constructor a field that is copied, and is LUS4022 for
one used once (`walk/expression.rs`, `taken_out`).

**Roles.** A member of the library the rules or the checker read plays
a role, a variant of `Role` (`luminus_names`, `role_table.rs`), read by one lookup
(`state/roles.rs`). A
declaration under `std` plays one by `#[role(name)]` (`state/attributes.rs`):
a second declaration is LUS1007, a shape the rule does not read LUS1015
(`walk/definition.rs`, `state_role`), and a form whose role the run lacks is
LUS1004, naming the form. A role the checker writes into terms carries
the type it is read at, as source text beside its variant, and a
declaration of another type is LUS1015 at its attribute (`walk/expected_types.rs`,
`fits_expected`). A call the checker writes fills a written binder by
its place and a binder with a default by its name
(`walk/expression.rs`, `call_with_defaults`), so the names of a role's
binders with a default are compared there and those of its written
binders are the declaration's. A rule that asks for a member
by the member its role names, an instance it reads, or `Content` and
`List`, reads it by its row in the data the check is given
(`luminus_rules`, `stated.rs`): the members of each module by row
(`Names::rows`), of the module of each block (`Program::rows`) and of
the modules of roles below (`Below::rows`). The rows it asked are told
back, and what each rests on, a role read or an instance whose
declaration failed, is read where the statement ends (`state/roles.rs`,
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
