# The elaboration

The elaborator's core on the checker (`scratchpad/kernel-on-machine/design.md`,
The elaborator's core). It runs beside the elaborator of today
(`luminus_elaborator`), which is read for what it found and copied in
nothing.

- **The language** is the checker's (`luminus_checker::language`), listed
  lifted over `Elaborating`, then the rules of this crate: the questions
  the checker asks of a term that is a hole (`holes.rs`), the action
  `Unify` (`unify.rs`), the block and the action of each member
  (`block.rs`), the language's equation of two values of one hole
  (`Solution` for `Solved`, `unify.rs`), and the action
  `Elaborate` of each form (`features`). No rule of typing is written here: what the
  elaborator adds is the reading of the source, the holes it opens and
  its searches.
- **The names** are the tables both elaborators read (`luminus_names`):
  the names of the file the blocks before give, and the
  modules of the run, each complete before the run and read by
  lookups, which the world holds (`Syntax`). What a name of the file and
  a path stand for is read over them here, before the run or where a
  form reads the name (`paths.rs`): a path through roots and modules
  ends at a member, and a statement that binds a name to what a path
  ends in makes no member; the frame keeps what it binds.
- **The frame** (`frame.rs`) lays the members from the syntax: a forward
  declaration and its definition are one member, whose signature is the
  declaration's type; what the definition writes of its type again
  converts with it (`block.rs`).
- **What a value is** is the checker's, and this crate reads it through
  the checker's reads: its reader, the store of values, weak heads,
  evaluation and the building of a context, and a level or a mention
  written back as a term. The walks that solve holes over those values
  are this crate's (`rename.rs`): the inversion of a pattern, the writing
  of a value under a hole's scope, pruning, and what a pair asks of
  `Unify` (`unification`). This crate makes holes, keeps their entries
  and tells them.
- **No order is written here.** Each kind of action says where its run
  stands (`runs.rs`, `Placed`); those of a later stage are choices
  (`Choice`), whose trial the engine opens. The stages of the choices
  and of the frames that read by a stage (`known_by`) are one list, the
  ways in the language's order (`ways.rs`): a stage is a way's place in
  it, and no other file writes one. Two choices at one place, and
  the value a class settles at, compare by structure (`ContentOrder`): a
  hole by what its maker said it is, a term from its root, a site by
  where it was made, never by a number the order of the steps gave.
- **Members read each other through facts of the block**: each
  member's work tells its `Signature` and `Body` once it has read them,
  every hole read through (`block.rs`); the checker's readers wait on them
  (`luminus_checker`, `member_facts.rs`).
- **What acts is an action**: a member's work (`ElaborateMember`), the
  writing of a node (`Elaborate`), the kind of a function type that
  writes no mark (`FindKind`), unification (`Unify`) and the equation
  make holes, fill them or open attempts, each with the
  `Acting` the engine hands its function; no question of this crate
  acts.
- **A member's work** runs in the block's own work, not in an attempt,
  and asks the checker's questions of terms with no hole where it can: a
  body is defined against its signature as told, and a definition that
  writes no type has its body inferred with its signature, then defined
  as read through (`block.rs`). A member that goes wrong refuses the
  block, whose explanation goes on past it, so each member that goes
  wrong on its own reports its error; one whose work reads what another
  got wrong reports nothing, the other's error standing for both. A cycle
  is one block, never split to report.
- **What the block asks at its end** (the copies, the instances that
  grow, the C type of each external that is a C symbol) reads members as
  written through, which names no node: the work of each member tells
  where each term it wrote through stands (`MemberPlaced`), and the try
  says such a refusal at the node of the hole written as that term
  (`block.rs`, `Placings`). How each external crosses is told for the
  names (`SymbolsFound`, `said.rs`).
- **The features** (`features/`, `scratchpad/kernel-on-machine/features.md`)
  are one for each construct of the language, as the checker's are: each
  owns its questions, actions and choices, declared in its own module, and
  talks to another only by asking, which the structure test of the CLI
  holds, with the shared modules it names and the exceptions it lists
  against the task that removes each. `Elaborate` is owned by `Forms`
  (`features/forms.rs`), and each feature performs it for its own forms.
- **A hole** is made in the work that decides it, by `made`, with
  what it is (`Hole`) as its description, which the engine keeps beside
  it and reads back (`entry`): it lives and dies with the hole. A type
  hole is made first, and names what the hole it types stands for. A
  hole that stands for a node posts its `Elaborate`, so the node is read
  once. A question of a node hole waits until it is filled and asks the
  checker's question of what was written, as it was asked. A `_` written
  where a value goes is no node a form writes: it is what the source
  leaves out there, found as a binder a call leaves out is
  (`Stands::LeftOut`).
- **Names are read where a type is written.** A class holds a type by
  its structure, and its head names no binder and gives none a default
  (`luminus_checker`, `holes.rs`), so a reader of the names, the
  defaults or the implicit binders of a type (the entries of a call, of a
  tuple and of a pattern, a lambda's parameters, a field by its name)
  reads the type through `written_type` (`holes.rs`), never a class: a
  hole its rule decides as the term written; the type hole of a function
  or a tuple, read from outside, as the term its form writes; any other
  node's type hole as what its questions say on the side of the node the
  reader stands (`Stands::Said`, `Side`): the names, with no scope and no
  levels, or where a binder writes `= e`, which names cannot carry, the
  term of this member the type is written at. A default `= e` only names
  give is refused as unwritten.
- **The forms of the syntax** are functions for `Elaborate`, each in the
  feature of its form, one layer each: the form, and a new hole for each
  part; the hole is filled with that layer. A hole that stands for a node
  is decided by its form alone: unification waits on it (`unify.rs`).
- **A value meets the type expected of it** where every form ends
  (`features/mod.rs`, `written`): a node with a type of its own, read
  where a type is expected, posts `Meet`, whose run fills its hole
  (`features/meeting.rs`). It is written as its form wrote it, but a word
  where the `Natural` or the `Integer` is expected, which is written read
  by `natural` or `integer` (`language/values.md`, Numbers). Its own type
  is read off its head with its parts not checked
  (`luminus_checker::type_written`), and the type expected only where it
  is a word. Those reads run in a frame (`known_by`) of the first stage,
  `Meeting`: where neither type is told but through the node, the frame
  is answered "not known" there, and the node is written as it is, as
  unification would have.
- **An operand** is its primary, then each postfix taking what stands
  before it, in one loop (`features/calls.rs`): a call applies it, a field
  projects it by the name the checker's reading of its fields gives
  (`luminus_checker::fielded`), or names a constructor where it stands for
  a type. What reads memory (a field through an address, an index,
  `.dereference`, `.pointer`) waits on the search for tokens and is
  counted apart.
- **The entries of a call** (`features/entries.rs`) are placed on the
  binders of its callee, each binder they do not fill left out and found
  as the language finds it; a constructor, a tuple and a former where a
  type is written are the same loop. What the source leaves out is that
  loop with fewer entries: a block with no value is the value of its type
  with no entry, read off a hole of its own once the head of the type is
  known, `Unit` where nothing tells it; a function with no `->` gives
  `Unit`; a bare name in a result is the parameter of that name given
  back; `_` for a binder is the `_` written there. A value given for a
  binder written `Content(T)` is its `.Initialized` where it is a `T`
  (`content_argument`): its form says so, or for a name or an operand
  its type read with none expected. A former of a `type`
  whose entries leave out a value parameter with no default, where a type
  is written, is a some-type, counted apart.
- **A form chosen by the role of the head of a type** (`features/roles.rs`)
  makes the holes of its parts, then reads that head with `Final`
  through the checker's one reading of what it plays (`played_at`), and
  writes the member that plays the role there: a number, a fraction, a
  list, `[e; n]`. A binder of that member the form does not give is left
  out, found by unification from the type expected. Where nothing tells
  the type of a number, its default is an action of the last stage
  (`DefaultTerm`).
- **An operator and a comparison** (`features/operators.rs`) read the head of
  the type of their operands the same way, and write the member the field
  of the instance the table gives there holds (`table.rs`), applied to the
  operands by the one loop that writes a call's arguments
  (`features/entries.rs`); the checker checks that call as any call.
- **The table of instances** (`table.rs`) is a lookup by slot, the trait
  and the former at the head of the type it is at, over the names
  (`Names::instance_at`), and what a field of an instance holds is the
  checker's reading (`luminus_checker::field_held`). A binder a call
  leaves out takes the instance at the slot of its type in an action of
  the fourth stage (`FromTable`), which requires it. The table a block
  gives the names is stated by the work of each member written
  `#[instance]`: once its signature is told, the checker reads the slot of
  its type past the binders of a function type (`instance_slot`), LUS1015
  where there is none or it stands in neither module, LUS1007 where a
  block before it fills the slot, and tells it (`InstanceFound`).
  Freezing states what the rules know of an instance of a judgment or of
  `View`; of a block not admitted, each instance keeps its place by its
  name (`said.rs`).
- **A tuple type and a tuple** (`features/tuples.rs`): a tuple type is written
  over its binders as a function type is; a tuple is a callee whose
  binders are those of the tuple type it is of, its entries placed on them
  as a call's are. Where it has no type to take it makes its own of its
  fields, from the source and the scope alone: at once where no type is
  expected of it, else as its default in the last stage.
- **A function bound by a statement and called at each end**, a join
  point, is written by one module (`features/joins.rs`), which the forms
  that bind one share: its binders are the
  type holes the source's binders made, mentioned again under a renaming,
  and its name is a variable of the scopes inside it (`Local::Join`),
  which a name, `self` or a label finds and a call reads the type of off
  the scope. A function inside a body is a function of its signature,
  checked and never inferred; one that calls itself is a function over a
  join point of its body (`features/functions.rs`). A row two leaves that
  are code take is a join point bound around its `match`, or in front of
  the statements of its binding, of the type of the form's hole, and the
  tree is walked again under it (`features/patterns.rs`); that the subject is
  none of each earlier row made only of constructors is a binder of it,
  `= _`, which each leaf's call leaves out to be found where it stands. A `loop` is a join point
  of its written variables (`features/loops.rs`),
  its body read with its ends as ends (`Reading::End`); a write binds its
  name again at the type of the variable it hides, which a scope's value
  keeps, a key where that variable is one. A `loop`, and a block or a
  `match` that writes a variable around it or holds a jump of a loop, that
  is a statement of a block is the entry of a label: a join point bound in
  front of the statement whose body is the rest of the block, a function
  of the variables the entry writes, the values used once the rest names,
  and the value where the statement binds it, which each end of the entry
  calls (`labelled`). So a written variable leaves a nested form through
  the label after it, and every call of a loop in it is a jump. A loop
  read as a value exits with its value. The order a join point that calls
  itself goes down by is found by the search of the recursion's lists from
  the calls its function makes, which the checker tells by the hole its
  function's kind is while the block states no order, and written in where
  its member's work settles the term (`block.rs`, `join_orders`).
- **A `match`, a binding by a pattern and a lambda's parameter that is a
  pattern** are written by one decision tree of rows (`features/patterns.rs`),
  walked whole as one decision before a term is written; a binding is
  statements that take a value apart along its row's path, the trees of
  the rows after `else` their other branches. A part such a form takes
  apart is a hole of its own, read as the rest of a block from the
  binding or as a lambda's body (`Reading::Rest`, `Reading::Patterned`),
  so the form writes one layer and the checker checks it first. Each
  split asks the checker what each constructor's branch is checked with
  (`branching`), and each hypothesis a branch states is the
  `Equal` of its role with every binder left out, which the checker
  requires to be its equation. A tuple pattern opens its place, the
  context of its fields the checker's (`opening`), each field a variable
  a hole sees, its projection beside it where it is one. The motive is a
  hole the type expected decides, or a branch's type where none is
  expected, made only where the tree writes a `match` of the core.
- **The search for tokens** (`tokens.rs`) is an item of the first stage,
  posted beside a decided hole for a hole the source leaves out asked for
  at a type held `tracked`: of what is in scope, a variable or its fields
  at any depth (`in_scope.rs`, `met_in_scope`), the one token of the
  request's head whose arguments the request fixes convert with its own,
  and that no statement bound since its variable used, is told, each
  argument it leaves open required the same as the token's. A statement's
  value is the hole its local keeps (`Local::Value`), counted by the
  checker. The count of the hole is the count of that token. A fact, of
  an `external` former held `ghost`, is the same search in the fifth
  stage, copied and never spent. The search builds, opens and moves no
  token: two candidates, or none, are counted apart.
- **A type's one value** (`one_value.rs`) is a step of a decided hole's
  item, where it reads the type as no goal (of a goal, a proof is the one
  value): where the checker reads the hole's type as one of one value a
  term builds
  (`luminus_checker::one_value_built`, a property of the type), a tuple
  type or a `type` of one constructor and no index, each field so, the
  hole is required to be that tuple or constructor with each binder left
  out, as a block with no value writes its value; each field is a hole of
  its own, decided in turn. `Unit` is `Unit.()`, and so is a proof whose
  claim computes to it. It is no choice of its own, which every frame a
  later decider opens would pay a barrier for.
- **A decided hole** (`decided.rs`) is an item of the third stage,
  posted by the question that asks for a hole the source leaves out at a
  type. Where the checker reads the type as a goal a `decided` term
  proves, the elaborator writes the goal closed over the locals it reads
  and the checker reads it (`luminus_checker::goal_read`): into a problem,
  which `luminus_decide` searches, or, for a judgment read off a type, by
  the walk that is its decision. The hole is told the `decided` term the
  checker checks. A goal no decider proves is refused only where the hole
  is settled at no value, under the code of the procedure its goal asks;
  one the closure leaves to a procedure not written yet is counted apart.
- **Decided equality** (`closure.rs`): where the arithmetic does not
  decide a proposition, the congruence closure of the equations and the
  differences in scope does (`luminus_decide`, `closure.rs`), under the
  binders of a goal of function type. Its explanation is written as a
  term over the lemmas of the library's roles (`symmetry`,
  `transitivity`, `congruence`, `.Reflexivity`), a projection of an
  equation of constructors, and the `match` with no branch; the checker
    checks it as any term. A number is a leaf, read through its holes
  alone: the arithmetic reads numbers; the equations of numbers the
  closure proves are given back to the arithmetic, each a hypothesis
  written with its proof, and the equations of numbers the arithmetic
  proves, that make two calls one, are given back to the closure.
- **A fact of function type** (`facts_applied.rs`): where a judgment's
  walk does not hold, each fact in scope `function (x..) -> J(P)` is
  matched against the parts of the type judged, its binders as unknowns,
  and given as the fact applied to what they matched, a hypothesis the
  walk reads as any fact.
- **Views** (`views.rs`): the facts the checker states through the view
  the table holds at a type's former, the range of each number read and
  each relation in scope read of the numbers, each a lemma written with
  its proof, a hypothesis of the arithmetic.
- **Cases** (`cases.rs`): where neither decides, a goal whose values wait
  on a `match` on a variable is that `match`, each branch a hole of its
  own (`Stands::Case`) that the check of the `match` asks at the motive
  at its constructor, which posts its decided hole: the deciders of a
  branch are those of any hole.
- **A hypothesis** (`hypothesis.rs`) is an item of the sixth stage,
  posted beside a decided hole: each variable of the scope whose type is
  a proposition, then its fields of records and tuples at any depth, the
  innermost first, is tried in a trial that holds to the end of its
  frame; the checker checks the one taken at the hole's type.
- **What a branch taught** (a pair compared under a refinement the scope
  of its flexible hole lacks) decides that hole only in the last stage,
  in a trial (`Taught`, `unify.rs`): the hole is decided by what holds
  where it stands where anything does.
- **What a statement declares besides its type** (`Declaring`, `block.rs`)
  is read from the syntax in its signature's attempt, so what does not fit
  is the member's fault: the kind the frame lays, what its attributes give
  (`attributes.rs`, one table: LUS1014, LUS1015, a `type`'s tag, a declared
  former's polarities and depth), and of an `external` the mark before its
  type and where `...` stands. `Declare` is asked of the term the type
  hole stands for, so a refusal of it with no place stands at that node.
- **A mark** is read in one place (`marks.rs`): what the prefixes at the
  head of a node say, by what they stand before. Every reader branches on
  that answer: a binder's class, a sort's, a function's kind, a `type`'s
  class (the frame and its forms), and a mark inside a type, which the
  checker's `MarkInside` judges since the term keeps no trace of it.
- **A member's fault is read off a root of its block's explanation**
  (`faults.rs`): the engine hands the world each root conflict of a
  refused block, and the world says it (`Runs::fault`) as a fault of a
  member, always, so no root is lost, and a member says every root of its
  own in the order of the source (`language/errors.md`). The explanation
  takes the steps in that order, so a conflict is met by the latest step
  it comes from, and one that rests on an earlier conflict is no root. Where it
  stands is read off what met first: the node a rule placed its refusal
  at, the innermost node whose check met it (a question of a node's term
  stands for the node, `luminus_checker`, `Asked::node`, and so does a
  form's question of what it writes; a conflict of `Unify` is said at
  the node of the question whose comparison posted the pair, else at the
  hole of its heads that comes last in the source); for two
  values of one class, the latest of the places they were told from,
  two heads the engine took apart at once being a mismatch
  (`ValuesApart`, LUS2001); the node a hole was made at for a cycle and
  a group stuck on holes; else the latest of the conflict's places in
  its member. Its member is the one written where it stands, else the
  one the refusal names, else the one written at the conflict's latest
  place, else one whose fact it waited on; else it is the block's work,
  said at its first member. A conflict's places hold
  those of what its run read, which other members told, so what met says
  more than they do; a stuck group and a choice's trial come with no
  place at all (`Engine.v`). An action that refuses (`Unify` among them)
  is a conflict that hands its refusal on (`Unanswered`); a refusal of
  the engine's there carries no fault and is said as one
  (`Wrong::Refused`). A group stuck on a hole is LUS2002 at the hole's
  node, passing over a hole one rule alone decides where another is
  stuck with it. Of a member's roots, the least by place is its error.
- **Which members are actions** is found by the try (`actions_found`,
  `block.rs`), since it depends on the bodies of the whole cycle: a
  member's work reads each member of the block as no action and tells
  what it found (`luminus_checker`, `actions.rs`); once every member's
  work has told its body, which it tells last, and nothing in the block's
  work can move, the try reads that whole, finds the least set by
  one walk from the members with a reason of their own, each at its rank,
  and states it, which freezing writes into the block it hands in. A
  member whose work read as none a member found an action has its
  questions asked again at the end, where the actions are stated.
- **The lists a recursion goes down by** are found by the try
  (`termination.rs`), as the actions are: while the block states none, a
  member's work tells each call of its cycle with what its arguments are
  of its parameters (`luminus_checker`, `CallsTold`), and the try reads
  them whole once every body is told, finds a list for each member, and
  tells them for freezing to state (`ListsFound`); the checker checks
  them where it admits the block. A member of a part that goes down by
  no list may go down by a measure the checker infers, which the core
  does not: it is counted apart. Where a definition holds what may not
  end is found the same way: each member's work tells the places its value
  holds (`HoldsTold`), and the try gathers them for freezing to state
  (`HoldsFound`). A member that calls one of its own cycle that holds
  something is counted apart: its work read that one as holding nothing.
- **The block's ends** are asked by the try in rounds: a refusal there
  that names a member is the one error of its statement, and the ends are
  asked again over the members of the other statements; one that names
  none, or a refusal of the levels, is each member's that stood.
- **The block proposed** (`proposed.rs`): where the block's question
  answers, what each member's facts told is frozen into a block laid as
  the frame is, the checker admits it as it admits any, and each lemma of
  an admitted block that states a rule of computation is asked whether
  it is one (`luminus_names`, `rules.rs`): LUS2051 at the name of its
  statement where it is none. The measure (`measure.rs`) reads what was
  proposed and compares it with today's block. Its run is labelled for
  the trace by the names its statements write (`Machine::trace_as`), so
  `block=NAME` of `LUMINUS_TRACE` takes it.
- **What the trace shows of the elaborator's data** (`readable.rs`): a
  place as the name its statement writes, its byte and the node's text; a
  value of a hole as its term, each binder and member by its name; a
  hole's description as what it stands for and where; a refusal as the
  fault it carries, described by the checker.

The tests are unit tests on terms written by hand into the store that
grows (`tests.rs`).
