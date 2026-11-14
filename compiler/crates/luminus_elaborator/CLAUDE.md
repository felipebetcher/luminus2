# The elaborator

The source into terms. It searches and proposes: it runs the kernel's
rules with unknowns over the block it is writing, freezes the block, and
the kernel answers whether the block stands. It holds no rule of the
language and writes no term: each part it hands a rule is a `Typed` a
rule answered, at an `Expected` a rule made, and the rule writes the
node (`compiler/architecture.md`, Who runs the rules). Where a rule does
not serve it, the rule changes in `luminus_kernel`. A part whose place a
later rule decides, as the scrutinee of a `match` that the rows take, a
field of a tuple that makes its own type, an operand that is a part of
the next, is walked apart (`Check::walked_apart`); the default branch of
a `match` is handed the scrutinee by its rule (`Offer::given_back`).

- `attributes`: the attributes of a top-level statement, read in one
  place: `tagged(W)` gives a `type` the bytes of its tag, which its
  former states; LUS1014 for a name that is no attribute, LUS1015 for
  `tagged` out of its place. The effects of `inline`, `noinline`,
  `cold` and `budget(n)` are not read yet.
- `crossing`: an `external` at the C boundary: the kernel's prototype of
  it (`luminus_kernel`, `crossing.rs`), LUS6010 and LUS6013 at the
  binder written, and its symbol and prototype kept in
  `Elaborated::symbols` for the table of the run (LUS6006,
  `luminus_cli`). `...` is no binder of the signature; where it stands
  is stated on the declaration (`expression.rs`, `variadic_place`).
- `blocks`: the statements of a file grouped into the blocks of
  `language/theory.md`, the strongly connected parts of what each
  statement mentions, each after those it mentions and in the order of
  their ends, by one walk of each statement that knows which names its
  locals hide. `reaches` is the
  same walk over the names of the roots: the paths a file writes from a
  root, read from its syntax alone, which is how a run knows its graph
  of modules before it elaborates anything.
- `definition`: `elaborate`, one block from its statements to an
  `Elaborated`: the frozen block, the names it gives, the place of each
  member, its diagnostics, what was not checked, and what it read of other
  blocks. A block that stands is shown to the kernel before it is
  shared (`Kernel::admit`, with `LeastRanks` to find the ranks of its
  levels): the kernel's walk keeps what the block states of its levels,
  and its refusal is LUS7001 at the member refused. The walk keeps no
  level: it writes a site on each sort and on
  each mention of a block that has a level, and none on a mention of a
  block with none. A cycle of levels is LUS2006 at the place the site
  that closes it was written.
- `expression`: the walk over an expression. Each form asks the kernel's
  rule for it and gives the rule the type of each part. A block is a loop
  over its statements and is written as one sequence; a pattern that
  takes a tuple or a record apart is a statement that opens it.
- `rows`: the rows of a `match` and of a binding by a pattern, written
  as the one level of constructors the core sees: a tree that splits the
  first place in reading order where the first row has a constructor,
  with the rows that test nothing there in the default branch. A body
  that more than one leaf that is code takes, counted exactly before the
  tree is written, is a join point in front of the statement, called at
  each such leaf, which proves there the facts of its path: that the
  scrutinee is none of the rows before made only of constructors. A binding
  by a pattern is the same rows with one that goes on with the block,
  each split a statement that takes the value apart; its rows read the
  type of the value where it stands, so what that type waits on is asked
  first, at last where it still waits (`unify.rs`, `pattern_asks`). A binding whose
  pattern has sides is the `match` of its sides, each giving the tuple
  of the names it bound, and the statement that opens the tuple; with
  `else`, the rest of the block is a label whose entry is the `match`
  of its sides and of its other branches, each side calling it; a
  pattern as a binder of a lambda is a binding of the binder at the
  head of the body.
- `literals`: a number and a list, each one node at the type expected
  of it, and a float, `from_bits(p, bits).x` of the bits Rust's reading
  of the decimal gives at `f32` or `f64` (a float at a precision that
  is a key is not read). A number whose type is an unknown, or an integer type whose
  sign or width is, waits as a step of the walk; when its definition
  ends it is of the `Natural`, or of the `Integer` below zero, where
  nothing runs, and LUS2002 where code runs. `[e; n]` at a `List` is
  `replicate`. Where a `Part` or a `Rational` is expected, a number is
  `fraction(n, 1)` of the module of its type (`part_fraction`,
  `rational_fraction`), LUS2039 for a part not above zero; a `Natural`
  where one is expected is LUS2001 with its conversion named.
- `literals`, `string`: a string, its bytes and the zero that ends them
  a key of `text_address` of `memory.lus` where code runs and of
  `text_of` where nothing does; `constant_address`, `.pointer` of a
  constant (`expression.rs`, `operand`). The `Frozen` of each, of
  `text_frozen` and `constant_frozen`, is read by the search where no
  access answers (`tokens.rs`, `thawed`). A file that writes a string
  reaches `std.memory` (`blocks.rs`, `writes_cells`).
- `arrays`: a list written where an array is expected, the array of
  its items where code runs (`Check::array`) and the list of its cells
  seen as the array where nothing runs; `[e; n]` the same, its count a
  closed number where code runs; a count other than the length expected
  walked at its own and cast. A list of cells where an array is expected
  (`expression.rs`, `fit_or_cast`, `checked`) is `Sized`, its length a
  hole decided at the end of the statement.
- `tokens`: the search for tokens (`language/tokens.md`). A call that
  leaves out a token of one value gives it last, with the binders its
  type reads (`luminus_kernel`, `Argument::Last`, `Check::given_last`;
  `tokens::calling` at each call, constructor and tuple): the search runs
  where the other arguments ended, so what a call bound in front gave
  back is in scope, and the binders its request leaves open are made
  after its moves. Among the tokens of its former in scope, a local or a
  field of one, that no use on the path spent (`Check::spent`), the
  address, the first argument of type `Pointer`, chooses by conversion
  and then decided equality: first those at the roots of the class of
  the address, each through the equations in scope that define a root
  (`addresses.rs`), then, where none of those answers, every other. An
  address is read as a root and steps; a token above the address asked
  is cut down to it a step at a time, and pieces below it are mended
  where their shell is at it, each piece found at its own address
  (`pieces.rs`, `cut_down`, `mended_at`); a token in the content of an
  access in scope is reached by cutting the access (`opened_content`). Pieces at one address are joined, the part
  asked split off, a free content forgotten where `.Uninitialized` is
  asked, and a `Frozen` thawed where no access answers a request that
  leaves its part open and frozen again after the statement, each a move
  bound in front; the token is then written where its binder stood. A
  request that waits on an unknown is answered at the end of its
  statement, where only a token as it stands answers it. A loop and a
  join point are handed every token the search could take inside
  (`loops.rs`, `handed_locals`, never the mark of a cell); at a call of
  a loop, one a use on the path spent is asked of the search, as a call
  asks one it leaves out (`carried_operand`), and its exits meet as the
  ends of a `match` do (`meetings`), so every token it carries comes back
  out of it but one an exit's value took. A loop that writes a
  local with an address hands on the value of the cell as an erased
  binder with no name, before the access, which holds
  `.Initialized(v)` of it (`with_cells`).
- `tokens`, the facts of the tokens: not written yet. The five facts
  (`bounded`, `apart`, `held_ranges_do_not_overlap`, `agree`,
  `below_frozen`, and `placed`) of the tokens in scope are hypotheses of
  a hole only where the hole speaks of what the fact speaks of: `placed`
  where the goal or a hypothesis not stated of a token mentions
  `address`, `size`, `align` or `Aligned`; `bounded` and the part of
  `below_frozen` where it mentions a `Part` or its operations; the others
  everywhere. A goal that holds an unknown speaks of everything. A fact
  of two tokens is stated only where a problem of decided arithmetic or
  of decided equality names what it speaks of in each token: the
  addresses for `apart`, the starts and counts for
  `held_ranges_do_not_overlap`, the contents for `agree`; it is not read
  of two accesses inside two fields of one record, which are apart by
  their paths. A request at an address that nothing ties to a second
  token reads no pair. This bounds the cost: a hole reads the facts of
  the tokens it mentions, so a scope of N tokens adds no fact, and no
  pair, to a goal that mentions none.
- `tokens`, the mend that waits: not written yet. A mend whose content
  asked holds an unknown (`.Initialized(v)` with one in `v`) and whose
  fields are all in the program waits, where the first mend fails, for
  the statement that asks it, which fixes the erased fields the mend
  leaves open from what the statement asks of the record. A mend at the
  end of a scope does not wait.
- `effects`: the logs of `language/syntax.md`, Where paths meet, not
  written yet. Where a result, an invariant of a loop or an exit asks a
  log with its entries left out, the entries are found by taking the
  index where the paths began off the other end of the index in scope,
  one step of the declared operation at a time: an application of the
  operation whose own entries are stuck, what a callee did, is one
  layer, and a `match` stuck on its scrutinee is a `match` among the
  entries. The proof that the index is the operation of the entries and
  the start is made of the unit and associativity lemmas `#[log]` names,
  `symmetry` and `transitivity`, and the token is cast along it. The
  search never reduces the operation over an index the program holds
  (rule 6 of `language/theory.md`, Rules).
- `expression`, `refined_path`: a `match` whose scrutinee is fields of
  records from a variable with no value opens each record on the way in
  front of its statement and is the `match` on the last name, so a path
  is refined as it stands (`syntax.md`, Refinement).
- `cells`: a local with an address, whose `.pointer` or index is taken
  in its scope or whose type holds an array: `cell` of `memory.lus`
  where it is bound, opened into its address (its name), its access and
  its frame mark, then the write of its value; a read by name,
  `mutable x = e;`, `x.pointer` and `x[i]` through its address; at the
  end of its block, before the value, `end_cell`, the search forgetting
  a free content; a path that leaves the block another way, a jump, an
  end of a part around it or a branch after `else`, ends it on that path
  after its value is named (`paths`). A field of an address, or of a local with an address,
  that `.pointer` ends is the address of the field (`field_address`),
  read off the record of the frame of the cell; one whose type names
  another field is not read yet.
- `meetings`: where the paths of a `match` meet. The first end that
  falls through fixes the tokens that leave; every other end answers each
  by the search, or by the token of its former that keeps the most of
  it; parts that differ are opened, erased fields of the result, compared
  from the top (anti-unification). The result is an unknown type each end
  waits on (`walk.rs`, `Step::Meet`), solved once every end is walked, so
  no branch is walked twice. A rule that reads the result before the
  ends are walked (a `cast` written for a proof, a proof or a class of a
  quotient taken apart, a motive refined for a scrutinee, a join point of
  shared rows, a statement that takes a value apart) decides the meeting
  first, with nothing crossing (`decided_before`). An end no value
  reaches fixes nothing and is asked nothing.
- `paths`: the one point where a path leaves a block, whatever the way
  out (`leave`): it names the value, ends the cells bound since the depth
  the way leaves to, and gives the value where the path goes.
- `library`: the names of the library the compiler knows, each a
  variant of `Name` with its spelling written once, and the one lookup
  of each: the names the rules know, what an operator, a literal or a
  trait stands for, and what the checker writes itself.
- `operators`: the one table from an operation and the number its
  operands are to a name of the library, and the table of instances: the
  instance of a trait of the prelude at a number, which the end of a
  statement gives a binder of that trait left out. A call of the
  function of an operation on its operands alone is the operation, read
  as its operator is. The call is written as any call. A comparison is
  its proposition where a sort is expected and the call that decides it elsewhere; the operands of a
  proposition over numbers meet in the `Natural` or in the `Integer`; a
  word where a number is expected is read by `natural` or `integer`; an
  operator of the machine is bound in front of its statement, and a
  tuple pattern on it names its result and its equation.
- `some`: some value of a type, which is a tuple type to the kernel:
  where one is formed, where a value is packed, and where a path, a
  pattern and a constructor go through to the value.
- `front`: a part that gives a new value, written as a statement in
  front of the statement in work, and the sequences such a statement can
  be added to: a block, the body of a function, a branch.
  A new form that walks a part and then gives it to a rule asks
  `front::named` after the walk; a new body that is a block of its own is
  walked inside `front::body`; a term kept across the walk of a later part
  is raised (`Elaboration::raised`) before it is used.
- `definition` writes a block once. The kinds of the function types
  that read a `type` while it lacks constructors are found when it has
  its last one, in place, and what branched on one waited for it.
- `actions`: which definitions of a block are actions, found in one walk
  of the reasons the rules logged; each binding of a call that leaned on
  a member not decided, whose value waited as an unknown
  (`front::decided_late`, `Role::Late`), is then a new value or its
  call, and the comparisons that waited on one are asked again.
- `termination`: which cycles of calls of the block are whole, closed
  when the statement that gives their last body stands, and the list
  each definition goes down by, found by strongly connected parts and
  one column at a time; LUS5001 where there is none. Where each holds
  what may not end is what its body logged, and what it held of a
  member of its own cycle is answered when the cycle closes, as a least
  fixed point, with LUS5003 where code had to end (`holds_of_part`).
- `decided`: the stage that decides a goal of arithmetic, at the end of
  a statement, from every hypothesis in scope; LUS3006 where the goal
  reads a `depth`. A fact of function type that bounds `depth(P)` is
  matched at each part the reading met as `depth` of an atom, its
  instance one more hypothesis (`judgment.rs`, `depth_bounds`).
- `judgment`: the stage that decides `Objective`, `Splits` and
  `Capturable` by the kernel's walk of the type (`luminus_kernel`,
  `judgment.rs`), answering at each part from the facts of the scope: a
  fact of the judgment's head, or one of function type whose binders are
  new unknowns its result fixes, kept by the head of that result
  (`unify.rs`, `Hypotheses`). The term holds the instances used and no
  certificate; LUS3007, and LUS4019 for `Splits`, where a part does not
  hold.
- `equality`: decided equality. A goal `Equal` at any type, `Empty`, or
  a function type to one of those, that the arithmetic does not read or
  does not refute, read with the equations, the differences and the
  constructors a default branch excludes in scope, a record of them by
  its fields, into the nodes of the closure (`luminus_decide`, `closure.rs`): each
  value computed one step at a time, a call kept where what it opens to
  is stuck, a value of a record read as its constructor at its fields,
  the positions of a head read off its type at its own mention, a tuple
  a constructor of one case and a field of a value that waits the head
  of that field. Numbers inside calls are asked of the arithmetic,
  quietly. Where the arithmetic does not refute a problem, what the
  closure proves of its atoms is read with it (group 2 of the hypotheses
  the checker makes, `of_atoms`), the products, quotients and
  remainders the reading read with an operand it proves closed among
  them, each a hole the closure solves. A goal of no decided equality
  that the arithmetic does not refute is decided where the equations
  alone contradict each other, two constructors or a value its own part.
  The explanation is written by the kernel as a sequence of steps
  (`luminus_kernel`, `proof.rs`): `symmetry`, `transitivity`,
  `congruence` over a function
  of one argument, or of the tuple of the arguments that differ and the
  propositions that read them, the tuple of the equalities of two tuples,
  a field of an equation of constructors, and the
  `match` with no branch for a contradiction; a refutation not found
  that waits on a `match` on a variable of a `type` with no index is
  searched again under each constructor (`Check::probe`), its proof the
  `match` on the variable (`by_cases`, a limit of splits that only
  refuses), and one that waits on a `match` on another value takes the
  value over by a new variable, with its equation and the hypotheses
  that read it over the variable (`generalized`,
  `Check::over_variable`), then splits the variable; LUS3002 where the
  goal is not proved. A `congruence` written for a move of the search, a
  hole or a request, must name nothing of the scope that a lambda does
  not capture (not written yet): the values it would name are passed
  first in a tuple, `function (held: H, x: A(held)) { .. }`, by
  `congruence_with` of the prelude; a value is a variable with its
  fields taken, and the tuple also takes each value whose type names one
  it takes. It is erased.
- `contents`: a hole of `Full(content)`, which a read asks, decided at
  the end of its statement from the hypotheses of its scope: of
  `.Initialized(v)` with `v` filled, or of `content_at(cells, i)` with
  the cells filled and `i` below their length; LUS4005 otherwise. A
  value is filled by a fact `Filled(v)` or `Solid(T)`, or where its
  layout computes and holds no array; cells by a fact, or read as
  written by the lemmas of the prelude. And the steps of the lengths:
  each `length` of a list that decided arithmetic reads, stepped by the
  lemma of the head of the list or by `array_length`, a hypothesis the
  checker states (`decided.rs`).
- `valid`: a hole of `Valid(T, bytes)`, decided at the end of its
  statement after `Full`: the one constructor of `Valid` at a value read
  off the bytes by the layout of `T`, and each field proved by
  computation (a type of one value, an equation whose sides convert, a
  tuple of goals), as `contents` decides `Filled`, by decided
  arithmetic, or by a lemma of `bytes.lus` kept while the value was
  read; `to_bytes(item)` at its own type by its lemmas, and an array by
  `read_cells_make_valid_array`; LUS3005 naming what failed. A hole of
  `Kept` is `.Alone` where each field holds by computation, and
  otherwise `.Exact` at the value `Valid` of the bytes reads, its bytes
  those by `bytes_of_valid_value` (`kept`). `Plain` is not decided yet.
- `measure`: the measure the checker finds where a loop, or a function
  written in a body, calls itself and no list of its binders goes down
  (`language/values.md`, How it ends). Its join point has a fuel binder
  from the start, whose measure is an unknown; each call in its body
  leaves the fuel out, kept with where it stands; when the body is
  walked, the measure is `0` and the fuel passed as it is where a list
  goes down, and otherwise the first candidate decided, at each call
  where it stood, to go down, else an order of them, chosen greedily from
  the table of what each does at each call (`order`, after Lean's
  `GuessLex`): LUS5005 where none is. The fuel's type is
  `Accessible(T, less, m)` over three unknowns, solved to the type of
  what the entry passes, `every_natural_is_accessible` or
  `natural_first_pairs_are_accessible` over nested pairs. A binder of an
  inductive type gives the candidate `nodes(x)`, which the reading reads
  on a value written with a constructor.
- `call`: the entries of a call, a constructor, a tuple, a lambda and a
  pattern read against the binders of the callee, what stands for a
  binder left out, and a `_`.
- `loops`: a write to a local, a `loop`, and a function written in a
  body that calls itself. A write binds a new local of the name, a
  constant where the local it hides is one; a part that writes a
  constant binds it again as a constant after it, and a loop that
  writes one gives its join point a constant binder, which the kernel
  refuses (LUS2034). A part
  that writes a local bound outside it gives the tuple of what is read
  of its writes on its way out and of its value, opened in front; a
  loop is a join point bound in front (`luminus_kernel`, `join.rs`),
  whose binders are its written variables, what it carries and its
  invariants. Its types, and what its parts in work are checked
  against while its body is walked, are written over its binders in
  place of the locals they stand for, as its body reads them
  (`Rebinding`). A join point, a loop and a label are handed the values
  used once that their body reads and every local whose type names one
  handed, with a name or with none, each found by the local it stands
  for (`Handed`, `Run::standing_for`), the dependents by an index of the
  scope (`Dependents`). A loop's exits meet (`meetings`): its result is
  decided once its body is walked, the result of its join point an
  unknown under its binders that the meeting solves; a loop none of whose
  binders takes a value used once carries no token and is decided before
  its body. A loop at an end of another part gives that part's result
  only where it jumps to a loop around it; any other is a value there.
  A write through an address, `mutable p.dereference = e;`, writes the
  cell and not the local `p` (`written_locals`). An end of a part is a
  block checked against that part's
  tuple type, where a jump stands; a jump anywhere else in code that
  runs is LUS5002. A function in a body whose body names `self` or its
  label is a join point called with its binders. A join point of a loop
  or of such a function, where the library gives a fuel, has one more
  binder, last, its fuel (`measure`). A block, `match` or
  `loop` that jumps out of itself and is the whole value of its
  statement is the entry of a label bound in front of the statement:
  its ends call the label with what it writes, its value and what is
  used once after it, and the rest of the sequence is the label's body
  (`label`). One inside an expression is LUS5006. What each part writes
  is read once a statement by the walk of `blocks`.
  A statement form that takes the value of a part that jumps out of itself
  some other way than by a name, as a pattern does, joins `label` where it
  walks it.
- `expression` reads `p.dereference` as `read(at = p)` or
  `move_out(at = p)` by the class of what `p` points to, bound in front
  and opened, its equation `same` taken apart so that the value read is
  the content (`dereferenced`, `front::taken_apart`), and
  `p.dereference.pointer` as `p`; `loops` reads
  `mutable p.dereference = e;` as the statement `write(at = p, value =
  e)`. Each leaves the access out for the search. A file that writes a
  step of Cells and paths reaches `std.memory` (`blocks.rs`,
  `writes_cells`).
- `local`: a member a block binds by name, written over the locals it
  mentions and those their types name, in the order of the scope: a
  function with a key, at the top of the block, whose first binders
  stand for those locals (a key a key, any other erased), its name a
  callee alone, each call the member at those locals and then at the
  entries written; and a `type`, a former whose first parameters stand
  for those locals, its name and `Self` the former at them.
  A new member a block binds by name goes through `local::over_locals`.
- `marks`: what the prefixes at the head of a node say, read in one
  place (`marking`), which every reader of a mark goes through.
- `walk`: a step of the walk that reads a type not known yet, kept on
  the unknown it waits on and taken up, in the scope it stood in, when
  the unknown is solved.
- `elaboration`: who runs the rules, `Elaboration`: the `Writer` of the
  kernel, which holds the builder and writes what the rules write, the scope
  as a tree that is entered again, the unknowns with what each stands
  for, what waits on them, and the trail of a comparison given up: what
  it solved, the unknowns it made, and the steps that waited and were
  answered inside it (`settle`), which wait again.
  There is one way to walk elsewhere and come back
  (`Elaboration::elsewhere`), and `attach` closes what a failed walk left
  open.
- `unify`: what the rules call where a comparison meets an unknown, the
  comparisons that wait, the end of a statement, where what a call left
  out is filled, and the end of a definition.
- `names`: the names of a file, and what a block gives the blocks after
  it: each name with whether it is `public` and what it stands for, a
  member, a module, or a definition that failed. `Names::finish` freezes
  them into the `Module` the file is, which other files read by
  `Module::field`, one lookup. `Program` is the modules of a run as a
  file sees them: the roots, what each path reaches, and the module of
  each block, a value a file is given when it is taken, which holds the
  modules it reaches. What a file reads of the modules below it besides
  their names, the modules of the library read by their names and
  whether one states a rule, is `Below`, in its `Header`: a file reads
  nothing of a module of its run it does not reach, so its module is a
  fact of its text, its name and the modules below it. A module is
  ordered among the modules by its height and its name
  (`Module::order`), the same in every run, for the rank of a
  definition (LUS2051). The names hold the rules of computation in force: those of
  the lemmas of the blocks before, in the order of the blocks of the
  file; the rules on a head of another module are that module's
  (`Elaboration::rules`). A lemma whose type states `Computes` is asked
  `rule_stands` once its block is frozen (`definition`), LUS2051 where
  it is none or where the head of its left side is of another module,
  and a rule a comparison reads is stated in the block as a mention of
  its lemma (`elaboration`, `rule_read`).
- `resolve`: what a name and a path stand for. The label of the function
  of a definition names the definition anywhere in its body, a lambda
  included, as `self` does where no function is written inside it
  (`Elaboration::self_label`). The scopes of a name,
  innermost first, the prelude's modules last; a path through a root or
  a module followed a step at a time to the member it ends in; and
  `stands_for`, which says that the value of a definition or of a
  binding is nothing but such a path, so that its name is bound to the
  module or the member and no member is made. A name a block binds so
  is no local: it is kept beside the scope (`Elaboration::bind_alias`).
- `usage`: what the classes and the count of uses refuse of a statement,
  as diagnostics. The rules log the count while the walk goes; the walk
  says where each part stands in the source, and the log is replayed when
  the statement is whole, since the class of a type may wait on an
  unknown until then.

An unknown belongs to the scope it was made in and is applied to nothing.
Making one, reading one and checking a variable against its scope do not
cost in the size of the scope; `elaboration.rs` says how. It keeps the
refinement it was made under: a branch entered since does not solve it
with a variable the branch learned the value of, and a comparison or a
walk that waits is taken up under the refinement it was left under. It has a role,
a `_`, a binder left out with its default, a token, the term of a walk
that waits, the kind of a function type that is not found yet, which
says what fills it when its statement ends and what is said where
nothing does. The kind of a function type whose result or binders are
left to be found waits on them: the question hangs on the unknown it
waits on (`Waits::Kind`), finding the kind wakes what waited on it, and
a call through such a type waits as a step of the walk.

The end of a statement fills what the statement left open, in stages
that each have one place in `unify.rs`: the value of a type that has
one, the search for a token, the table of instances, the decisions of
proofs with the hypotheses of the scope the unknown was made in, and the
default. Each unknown holds where it was made (`Standing`), and a stage
that reads the hypotheses or the locals of a scope to decide one takes
an `Own`, which only `unify.rs`, `in_own_scope`, makes, standing there:
so no stage decides an unknown from another scope. A walk kept to be
taken up and a call of a join point with a fuel stand where their
unknown was made. A token is searched for where its call ends
(`tokens.rs`), and the stage of the search answers one that waited
there; the table is asked again when the definition ends, where
the number it reads was open. Of the decisions of proofs, first the
hypothesis in scope: an unknown whose type is a proposition, or a fact
of a declared former, takes the innermost variable in scope, or field at
any depth of a record or of a tuple in scope, whose type converts with
it. The hypotheses of the scope are kept by the head of their type and
entered when one is first asked for, so a question costs the hypotheses
of one former (`unify.rs`, `Hypotheses`). Then decided arithmetic
(`decided.rs`): an unknown of a `_` or of a binder left out with no
default, whose type is a goal the kernel's reading decides, is read with
every hypothesis in scope. The laws of a fraction type the reading asks
for (`Run::fraction`, `Run::fraction_law`) are found in the module of the
type and stated among what the block read (`Block::rules`). `luminus_decide` searches the problem. On a
refutation the unknown is the `decided` term of the hypotheses the
certificate names (a `Lexicographic` goal is decided as its two cases,
each field a new unknown the stage decides, `lexicographic`), read and
searched again alone (the hypotheses of
the scope, what the checker makes of an equality of fixed integers among
them, `of_fixed_values`, then the built-in facts of each `natural(x)` and `integer(x)`
the first reading met as atoms, each a call of the lemma of
`fixed_integers.lus` at the atom's own arguments, `built_in`), closed over the locals
with no value they and the goal read, and read where the unknown
stands as the kernel reads it (`Check::solve_decided`). A hypothesis whose proof holds the hole itself,
as the name a statement binds to it, is set aside. A hole whose goal is
not read yet, or that does not hold where a hypothesis was not read,
each for an unknown not solved yet, or whose certificate uses a proof
that holds an unknown the hole may stand in the solution of, keeps the
hypotheses of its scope and waits on that unknown (`Asked::Waiting`,
`Waits::Decision`): it is decided again with them, back where it stood,
once the unknown is solved or when the definition ends, and a proof
found then to hold the hole is set aside. A goal that holds under the
values found is otherwise LUS3001 with those values. It is LUS3008 where
those values give a product of unknowns another value than its factors'.
The budget of pivots is LUS9002. A goal whose type still waits on an
unknown is decided at the end of the definition. A type written under
binders that close before their statement ends, and the value of a
block, are answered while their scope stands. The signature of a function
written with its body, compared first with the type expected of the
function, and the written type of a binding, are each ended so before
what they type is read (`expression.rs`, `Before`). A later phase gives its
answer at its stage, and adds no other pass.

Visibility is two lookups and nothing else. A name of another module
is read through `Module::field`, which answers LUS1005 for one that is
not `public` and LUS2011 for one the module has not. A constructor is
written through `Elaboration::may_write`: a value built with or without
its type before the dot (`expression.rs`, `constructing`), a branch of
a `match` and of a binding with `else` (`rows.rs`, `arms`), and a
pattern that opens a record (`rows.rs`, `opens`), which or-patterns and
patterns inside patterns come down to. A field path reads through any
constructor a field that is copied, and is LUS4022 for one used once
(`expression.rs`, `taken_out`). Each lookup of a name in another module
is kept (`Elaborated::names_read`).

A top-level declaration of the library, a file whose `Header` says it
knows (a module of the root `std`), that has the name and the shape of a name the
rules know is stated so in its block, and each member is stated to give
a proof where the result of its type is a proposition. A `match` on a
proof of `Equal` whose type expected is no proposition, whose branch
refines a variable that nothing else in scope names, is written as a
`cast` along an `ap` (`expression.rs`, `transport`), its branch walked
with the name of the variable bound to the other side.

The hypotheses of a branch are names of the scope that the source cannot
write, entered after its fields (`rows.rs`): the stage that finds a
hypothesis in scope reads them as any other. Those of a default branch,
that the scrutinee is no value of a constructor with a branch of its
own, are written by the rule of a function type (`rows.rs`,
`excluded`). The rules reach `Equal` only through a mention, so the
type of a hypothesis is the `Equal` of
the prelude, whatever the file binds that name to (`expression.rs`,
`known_name`), and a branch that has one in a run with no prelude is
LUS1004. A `match` on a class of a quotient that gives data takes for
its proof the innermost local that proves it, or that gives it at the
two values and the proof that they are related, or else the hole the
checker decides under them (`rows.rs`, `respected`).

A `T` where a `Content(T)` is expected is its `.Initialized`: a
constructor or a literal is walked at `T` and a name or a call whose
type is `T` is wrapped (`expression.rs`, `initialized`).

A value of a type that stands where another is expected, the two one
former at arguments a proof in scope shows equal, is cast along each
proof, left to right (`expression.rs`, `cast_where_equal`); where no
proof in scope shows two values equal, the hole of their `Equal` is
decided there, quietly, by the arithmetic or decided equality: a goal
that does not hold is no cast and no error (`decided_equation`). A tuple
with no type to take, where several fields hold one local that a later
type names, states after the last of them that each other one equals the
first.

What is read of the language: definitions with and without a type, forward
declarations, `external` with `...` and its symbol, `type` with parameters, function types,
functions, lambdas, calls, constructors with and without their type before
the dot, entries by name and by position by the class of the callee,
implicit binders and their defaults, binders left out, `_` as a hole and
in a signature, a function with no `->` and a block with no value, a
result tuple with bare names of parameters, a lambda that binds an
implicit binder by name, `type` with indices and the result each
constructor writes, a `type` declared ahead, some-types, `match` with
patterns that nest, or-patterns, `as`, a name or `_` that takes any
value, no row at all, and the refinement of each branch, a binding by a
pattern on a type of several constructors and with `else`, `self`
and `Self`,
the names of the file, blocks of statements (a binding with or without
its type, a statement whose value is dropped, a pattern on a tuple or on
a record, patterns inside it and `as`), tuple types, tuples with and
without a type to take, a field of a value, a `match` on a record, a mark
at the head of the type of a binder or of a statement, `ghost
function` and `tracked function`, a call that is no term as an argument,
as a callee, as the value a field is read of, a pattern opens or a
`match` looks at, a function written as a field of a record at the
top level, a function that calls itself or others of its cycle,
`self` inside a lambda included, an or-pattern in a binding, a pattern
as a binder of a lambda, a mark before the type of a declaration, a
some-type whose former leaves out a parameter with a default, a number
at the `Natural`, the `Integer` and an integer type, a list, `[e; n]`
at a `List`, every operator at the numbers, at the integer
types and at the floats, a float literal, the table of instances and the functions of operations of the
prelude at those numbers, a name of a member standing unapplied where a
function is expected, a key `name: constant T` on a binder of a definition or of a
declared function, `constant` at the head of the type of a statement,
`name = constant e`, `constant e` elsewhere, a function the checker
runs (`-> constant U`, `Kind::Checked`), which is bound in
front of its statement as a constant where code runs and changes
nothing where nothing runs or at the top level, a write to a local,
`loop` with its calls, its `break`, its invariants and `unbounded`,
and a function written in a body that calls itself by `self` or by its
label.
Any other form is LUS9003, "the compiler does not read this yet". Not
there yet: the value unification
would give, in the message of LUS2021; a write through an index of a
local with an address; a part whose walk waited on an
unknown and that then gives a new value, which has no statement to be
bound in front of (LUS2002); a loop whose carried token changes its
type other than by a write to a cell, whose rounds open what differs
(`language/values.md`, The carried type); a token given back in the
entry of a label, which does not reach the label's body; a part a
`match` on a variable leaves different, which is an erased field and not
the `match` of the scrutinee over them; a token in a field of a local a
loop carries, given back by a use of that field, which the call does not
carry as the whole local; a branch no value reaches in a `match` whose
tokens cross (LUS9003); a vector; a name
of a binder standing unapplied, which is checked
as it stands. A term in a message is not
written: a mismatch says no more than its code and its place, and a
definition is not yet printed behind its module.

A test of what the compiler says of a program is a program of
`tests/elaboration/`, of `tests/usage/` for the classes, the marks and
the count of uses, of `tests/actions/` for rule 6 of Rules, of
`tests/levels/` for universe levels, of `tests/inductive/` for a `type`
with indices, positivity and some-types, of `tests/matching/` for
the rows of a `match`, refinement, `else` and two `match`es that wait,
of `tests/propositions/` for proofs that convert, hypotheses in scope,
rule 4 and the classical module, of `tests/literals/` for numbers,
lists, the functions computed on closed numbers and the arithmetic of
conversion, of `tests/arithmetic/` for decided arithmetic, of `tests/judgments/`
for `Objective`, `Splits` and `Capturable`, of `tests/operators/` for the operators at the numbers, as
propositions and at the integer types, of `tests/equality/` for the rows of
`Equal`, casts, quotients, equal types and decided equality, of `tests/constants/` for
keys, constants and what the checker computes, of `tests/memory/` for
layouts, addresses and cells, of `tests/externals/` for what crosses to
C and one C type for each symbol, of `tests/traits/` for
the table of instances, the functions of operations and a name standing
unapplied, and of
`tests/termination/` for recursion, cycles, a fuel and when a definition
unfolds inside its block, and of `tests/modules/` for paths, visibility,
the prelude, roots, cycles of modules and rules across modules, each a
folder of several files.
`tests/elaborator.rs` holds what no program shows: the grouping, the
reads, the site of a value written back, a sequence written back, a body
of thousands of statements on a stack that may not grow, thousands of
calls that each leave a binder out and hold a part that waits, a
cycle of thousands of actions with the rank of each, which ends by a
list the block states, the lists found for a cycle, a `match` of a few
rows over a type of thousands of constructors, thousands of bindings
with `else` in one sequence, a pattern nested sixty deep, a `cast` and an
`ap` written by hand that the kernel admits or refuses, programs shaped
like mathematics at a size and at twice it, with what their blocks state
of levels, and what a number costs: a sum and a product of numbers of
thousands of digits within one bound of steps, a computation in steps
that follow the bits, and a list of a million items as one literal on a
stack that may not grow.
