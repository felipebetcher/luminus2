# The values

Values and their evaluation: what can be said of a term without a rule
of typing (`language/theory.md`, Conversion and equality; Lean's and
Rocq's kernels hold the same apart from their typing). The rules type,
convert and write back; they hold one `State` of this crate for a check
and reach it only through its interface (`luminus_rules`, `Check`).

It depends on `luminus_terms`, `luminus_levels` and
`luminus_structures`, and `luminus_rules` depends on it. It reads the
block in work through its `TermBuilder`, which the rules' writer lends
(`Writer` derefs to it), and frozen blocks alike: a closure names its
instance, and the instance its block. It knows no rule, no type, no
count of uses and no fact about levels. No field is public: the region
is read by handle (`Region[closure]`) and a node by its getters. The
rules change the region only through `Values` (`State::values`): the
values they make, the refinements they put in force and end, the
answers they keep, the few things they write of a local (its binding,
origin and binder), and the marks of a check. Every other change of
the region is the crate's own, and a node holds no fact of the rules:
what a binding holds that may not end, what it leans on and whether its
function's type calls through it are the rules' tables.

- `value.rs` is the values and the region of one check that holds them:
  the nodes by kind, environments and frames, instances of blocks, the
  locals with their bindings and refinements, the trail and the
  readings. A refinement defines a variable or puts a rule of
  computation in force (`RuleInForce`, as "an allocation never fails"
  in a run of the checker), and an answer that read either lives in it,
  so no answer depends on what was in force where it was found. What whoever reads values keeps beside the region and must
  follow its refinements and the position is told each change through
  `Follows`, three methods the rules implement for their memos
  (`luminus_rules`, `conversion/memos.rs`): a refinement came into force, the
  innermost one ended, the position moved.
- `evaluate.rs` is the machine (`State`): the reading of terms through
  instances, mentions, the stack of the machine and its cells, forcing,
  the steps, the stack the walks of a check grow, and the bounds it
  spends (`Bounds`, which the rules make of their `Limits`).
- `collect.rs` is the collection of what a run made and nothing reaches.
- `answers.rs` is the memo of an answer with what it read.
- `reads.rs` is what a term reads of its environment.
- `levels.rs` is universe levels as values: a level is a path, made
  once, and a found level the `max` of some; the facts are the rules'.
- `numbers.rs` and `floats.rs` are numbers and floats as values, and the
  steps the machine computes on closed numbers.
- `holds.rs` is what a definition holds that may not end, read from what
  its block states, which evaluation reads to leave such a one unopened.
- `enumerations.rs` is the types of the library whose constructors a
  rule reads or builds by their place.
- `limits.rs` is what evaluation refuses (`Wrong`), the budgets
  (`Budget`), what evaluation spends (`Bounds`) and its shortcuts.

Each module uses only `value.rs`, `limits.rs`, `answers.rs` and those
listed beside it in its header, but `evaluate.rs` and the reading
`impl`s of `State` in `levels.rs`, `numbers.rs`, `floats.rs`,
`holds.rs`, `reads.rs` and `shape.rs`, which are one machine and call
one another.

- Evaluation is one machine with its stack in the heap (`evaluate.rs`,
  `Pending`): what waits for a value is an entry of at most 40 bytes,
  and `evaluate`, `force`, `weak_head`, `unfolded` and `eliminate_value`
  are entries of one loop. Nothing of evaluation nests on the stack of
  the thread, and its bound is the steps of its `Bounds`. `apply`, `scrutinize`,
  `sequence_from` and `field` are each the one text of their rule and
  are given a forced value. The cell of a neutral holds the neutral
  with its head opened one step, which reads no variable; towards a
  weak head a neutral that eliminates an elimination waits on the stack
  while what it eliminates is opened, and what its elimination then
  gives is an answer of the region (`Region::through`), kept with what
  it read. A rule of computation reads the calls
  opened on the way through both, and through a step taken again where
  it read a refinement and so kept no cell (`luminus_rules`,
  `computation.rs`, `read_until`).
  A rule that computes a new form adds a case to `enter`, and where the
  form waits for a value, a variant of `Pending` with its case in
  `resume`; it never calls `evaluate` or `force` from inside the machine.
  What waits and what a neutral eliminates are one thing: a variant that
  can meet a value which waits has an `Elimination`.
- A term in an environment has one value in a check, its suspension
  (`Region::suspended`; `evaluate.rs`, One value of a term). A part
  holds it (`luminus_rules`, `Typed`, `Check::value`); a term a rule evaluates outside
  the machine is forced through it (`State::evaluate`); the machine
  reads it at the subject of a projection, the function of a call and
  the scrutinee of a `match`, and makes none there. A forced value is
  kept only where nothing read rests on a refinement or the position
  (`Region::keep_forced`); one headed by an unknown is that unknown,
  read through its solution. So an environment must fix its values: a
  frame is given each value once, and `Telescope` is neither `Copy` nor
  `Clone`; a walk over binders that binds walks a telescope of its own
  (`luminus_rules`, `Check::telescope_anew`). A member is one value under its mention,
  wherever it is mentioned (`State::member`, `rigid_member`).
- An environment shows at least one value of its frame, so one scope is
  one environment (`value.rs`).
- A run of values (`Arguments`) and a frame are read and given through
  the region, by a position in them, inside the crate as outside it
  (`Region::argument`, `arguments`, `frame_value`; `Region::give`,
  `give_in_frame`, which `Values` offers the rules), and a part of a run
  is asked of the run (`first`, `skipping`, `last`), none where it holds
  fewer. Where a run or a frame starts among the values is the region's
  alone (`value.rs`, whose index readers are private): no reader adds a
  position to a start, a value is given only inside its run, and none is
  read past the end of a run into the next. The one exception is the
  collection, which moves values and slides each start (`collect.rs`).
- A value headed by a member is read by the question its reader asks,
  each one `match` that names every kind of value, so a kind added is
  read in each: the head of a type or a call of a member with no body
  (`AsItStands::member_applied`); the constructor a value is written with as
  it stands, its node (`AsItStands::constructor_applied`), or with a number or
  a list read as its constructor (`State::constructor_of`, and `taken`,
  its number and its fields); and every member applied alike, for a
  reader that writes the value again or walks its parts
  (`AsItStands::application`). A reader of a constructor reads its number,
  its parameters and its fields off the node, and asks no declaration.
- Every other question asked of a value is a method beside `Value` too,
  a view of the value as it stands (`AsItStands`, which
  `Value::as_it_stands` gives; a rule asks them of `Settled`,
  `luminus_conversion`, `weak_head.rs`), one `match` that names every
  variant: the local it is (`local`), its neutral (`neutral`), the parts
  of a sort (`sort_parts`), the binders of a function type
  (`function_type`), the fields of a tuple type (`tuple_type`), the
  closure of a function (`function`), a tuple (`tuple`), a member at
  its arguments (`rigid`), a literal (`literal`), the equality of two
  types of one shape (`over`), an unknown (`unknown`) and a term not
  forced yet (`suspended`). How a
  value stands is a grouping (`blocking`, `Blocking`): whole, on a
  variable (with the variable or the neutral, `StuckOn`), on an
  unknown, not forced; a reader matches it naming each
  group, so a variant added is weighed once, in `blocking`, and a group
  added at every reader. A view of one variant is not a grouping: a
  variant added is weighed once in each view, and at no reader, which
  takes the view's "none" for it. The head of a neutral and what takes
  it apart are asked the same way (`Head::local`, `definition`, `cast`, `member`,
  `unknown`, `unopened`, `join`; `Elimination::arguments`, `case`,
  `projection`, `address`).
- A constructor at its arguments has a node of its own
  (`ConstructedNode`): one run, the parameters of its type and then its
  fields, and where the fields begin, which its maker reads off the type.
  Every value a member heads is made by `State::member_at`, which reads
  the declaration, or by `constructed`, so a constructor at its
  arguments, or one of no binder alone, is never a rigid value; a
  constructor that takes binders is one alone, a function. The node has
  one maker, `ConstructedNode::new`, which takes what the declaration
  says (`ConstructorShape`, made only by `State::constructor_shape`) and
  refuses a run that is not the parameters and the fields; a declaration
  it cannot read is refused, never read as a member applied.
- An unknown is read in an environment: its value holds the environment
  cut to the binders it was made under, and its solution is a term
  evaluated there.
- A check holds one `Region`: the values, cleared between checks, so no
  value outlives its check. `Region::checkpoint` and `rollback` bring it
  back by the lengths of its tables and the trail of its cells, and
  name every field, so a field added does not compile until it says how
  it comes back.
- `collect.rs` drops what a run of the machine made and nothing reaches,
  during the run and at its end, and slides the rest down. What is older
  than the run never moves, so the rules, which hold values by index,
  never see one move: a collection runs only at the head of a turn of
  the outermost run, and evaluation calls no comparison. Three things
  keep it right, and whoever adds to the region keeps them:
  - a new kind of node says which of its fields name a value (`each`),
    and has its table among those of `Young` and of `Region::collect`;
  - a new answer the machine keeps during a run, or a new place a run
    holds a value between two turns, is shown to the collection, as
    `through`, `stuck`, `mentions`, the control and the stack are;
  - a cell of a value older than the run is written only through
    `Region::unfold`, `force`, `solve` and `give`, which note it.
  A build with assertions checks after each marking that nothing kept
  names a value dropped. When a collection runs is of the `Bounds`
  (`luminus_rules`, `Tuning::collection`), and changes no answer: the programs of `tests/` and the tests of
  the checker are checked again with one at every turn, and with one
  at every turn it may run at, and must say the same.
- What is kept to answer again is an `Answers` (`answers.rs`): of the
  region, what an elimination gives through a spine and that a neutral
  waits; of the rules' memos, the pairs found one, the types of terms
  and of values that wait, what the walk of a type found, and what a
  call of a declared member computed to, by its shape. An answer is
  kept only through `Answers::keep`, which takes what its reading read
  (`Reads`, made by `Region::reads_since`), and is read only through
  `Region::answer`, which tells the reading in work what it rested on.
  It lasts the check where it read nothing that may change, lives in
  the innermost refinement it read, goes when the position moves where
  it read a member of the block in work, and, where more knowledge may
  change it (`Waiting`), hangs on each unknown it met and is not read
  under a refinement that came in after it. A memo states its kind by
  its type, so a new one cannot leave out what may change.
- The cell of a neutral holds one step, or, once an opening ended at a
  value that is no neutral with nothing read that rests on a refinement,
  that value (`NeutralNode::whole`). A step whose evaluation read what a
  refinement gave, or a member of the block in work, is no cell at all,
  since a cell outlives the refinement and a move of the position: a
  definition opened where its cycle is whole would otherwise unfold
  through its cell at a position where it is not, and a walk may go back
  from the position where every cycle is whole to that of a body. A step
  that went past an argument of a list that waits on a variable with no
  value (`Region::passed_a_variable`) holds until a refinement gives a
  variable a value, which may make that argument a piece, where the call
  does not unfold (`language/syntax.md`, When a definition unfolds): its
  cell is listed and that refinement empties it (`passed_cells`), and no
  weak head or forced value read past one is kept. An opening takes a `Since` where it begins, and evaluation
  writes a cell only through `Region::keep_step` and `keep_weak_head`,
  which take it and ask what was read since: a new step of the machine
  cannot keep a cell without that question. A cell a rule that compares
  fills (`unfold_compared`) asks it of the position from where the walk
  of its spine began, and is never opened through for that. Conversion asks
  `State::stepped` for the step, which makes it again where the cell
  holds the weak head.
- What an answer read that may change is noted by the region in one
  place, never by a rule: each unknown a read finds unsolved where a
  rule reads its head (`Region::met`, written by `State::force`,
  `weak_head` and `eliminate_value`), beside the reads that rest on a
  refinement (`dependent`), which refinement each read
  (`refined_reads`), each step past a variable with no value
  (`passed`, and in `refined_reads` for a reading), and the reads of a member of the block in work,
  which rest on the position (`positional`, written by
  `State::declaration`, `is_action` and the unfolding of a definition of
  the block). A reading begins where the rules ask the region where
  it stands (`luminus_rules`, `Check::reading_starts`) and ends with
  `rests_on`, `read_under`, the deepest refinement in force it read,
  where what it found holds, or `reads_since`, all it read, which an
  answer is kept with; nested readings save nothing. A reading whose
  answer comes of what follows takes back what it read
  (`Region::unmet`).
- `numbers.rs` is numbers in binary. A value has one more kind of node,
  the literal: a closed `Natural`, a closed number more than a value, an
  integer of a fixed type, a list. The magnitudes are in one table of
  words of the region, which the collection slides. A magnitude is made
  only through `State::magnitude`, which refuses (`Budget::Space`) a
  number the bound of space cannot hold alone and one the table, indexed
  by 32 bits, cannot: one operation makes a number of any size in one
  step, before the bound asked at the turns of the machine sees it. `constructor_parts`
  and `constructor_form` are the one place a literal is read as the
  constructor it stands for. A call of an operation of the `Natural` the
  machine computes (`computed_operands`), or of a view, is one step of
  the machine: its operands are opened on the machine's own
  stack, each through every layer of it, so `.Successor` over a number
  is the number, and `operate` gives the answer from the routines of
  `luminus_structures::natural`, or says that the definition goes on.
  The operand every equation of the function takes apart is opened
  first, and where it waits the call is opened by its definition and no
  other operand is (`numbers.rs`, `taken_apart`): a product by a closed
  `c` of a value that waits is a step, not `c`.
  Each operand has a second slot, what it is more than as the call or
  a constructor held it (`Operands`), and an answer of an order or a
  difference that is the call again, with the shared closed part
  dropped, or an operand, as `truncated_difference(a, 0)`, is built on that slot,
  never on the value opening gave (`operate`, `as_held`): the
  definition calls itself on the fields its `match` binds and then
  waits on them, and gives `a` as written, so the two give one value,
  and a rule or the reading of numbers reads a call there whether the
  machine computed in binary or not.
  `stated_computed` (`luminus_rules`, `known.rs`) checks the equations that define the
  function with `State::computing` off, so no equation is answered by
  the step it justifies; the top of the module says what is trusted and
  why the equations fix the function.
  A new literal is a variant of `LiteralNode`, with its fields shown to
  the collection (`each`) and its reading as a constructor in
  `constructor_parts`. A new operation computed in binary is a variant
  of `Operation` (`luminus_terms`), its operands in `computed_operands`,
  the one its equations take apart in `taken_apart`,
  its equations in `stated_computed` (`luminus_rules`, `known.rs`), its step in
  `operate`, and what its role is known as in the row of the role
  (`luminus_names`, `role_table.rs`).
- `shape.rs` is the shape of a value as it stands, each node numbered
  once in a table, so that two values of one shape are found as one;
  the reading of numbers finds a value and an atom by it, and conversion
  a call of a declared member it computed. A table held across the steps
  of a check comes back to a mark with the region.
- `enumerations.rs` is the types of the library whose constructors a
  rule reads or builds by their place, each an enum of one table that
  numbers and names them, which every rule reads through: a
  constructor's number is a `ConstructorNumber` (`luminus_terms`), which
  no literal matches and which the table alone makes from a number. The
  role of each type checks the library lists those names in that order
  (`luminus_names`, `role_table.rs`, the row of the role), and the
  structure test that each table is checked there and that no other
  place reads or makes a number (`RAW_CONSTRUCTOR_NUMBERS`).
