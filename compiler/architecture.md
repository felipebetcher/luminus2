# Architecture

The compiler is thirty crates. A dependency points down this table, and
no crate depends on one below it.

Each crate's manifest declares its group (`[package.metadata.luminus]`),
and a dependency crosses from one group to another only where the wall
of `luminus_tidy` (`walls.rs`) allows: base on base; syntax on base;
source on syntax and base; rules on base and rules; solvers on base and
the facade of the rules; checker on base, source, solvers, checker and
the facade of the rules; run, the program, on base, syntax and source,
and on the rules and the checker through their facades. The one edge
that crosses it today, the program on `luminus_names`, is pinned there by
its count. The tidy reads this table against the manifests.

| Crate | Group | Holds | Depends on |
|---|---|---|---|
| `luminus_structures` | base | the structures every crate uses | nothing |
| `luminus_target` | base | the targets a run checks and builds for: their list, their names, the machine the compiler was built for | nothing |
| `luminus_terms` | base | core terms, their constructors, the frozen block | structures |
| `luminus_universe_levels` | base | universe levels as data: the facts a check keeps, what a block states of them and its check, the ranks | terms, structures |
| `luminus_values` | base | values and their evaluation: values and their nodes, environments, the region and what a reading read, the state of a check and the machine (`evaluate/`), collection, numbers as values | universe_levels, terms, structures |
| `luminus_copies` | base | the erased copies of a build as data: each copy that runs with only what runs in its body, the layout of each slot of its frame and the parameters it gives back in place, the layouts of the build each once by its shape with the machine kind of each scalar, the declared functions it calls with their C prototypes and the row or symbol each runs as, the data symbols it reads the addresses of, the constants it holds, and how a value crosses to C (`CType`) | terms, structures |
| `luminus_rules_block_in_work` | rules | the lowest layer of the rules: the block in work with its open entries, the rows and rules of computation in force, what a rule answers and refuses, and the view of these parts of the check | values, universe_levels, terms, structures |
| `luminus_rules_conversion` | rules | the second layer of the rules: weak head, the rules of computation in force and the steps a comparison opens (`reduction/`), conversion and what it leaves blocked (`comparison/`), what conversion asks of a type (`types/`), and the reading of numbers (`arithmetic/`) | rules_block_in_work, values, universe_levels, terms, structures |
| `luminus_rules_layout` | rules | how a type lies in memory: `layout(T)` and `rep(T, v)`, the externals conversion opens and does not define, which it reaches through the two functions the check is made with (`Externals`), and how a value crosses to C | rules_conversion, rules_block_in_work, copies, values, terms, structures |
| `luminus_rules_use_count` | rules | the third layer of the rules: the log of the count of uses, its one replay and the analyses it calls, looks | rules_layout, rules_conversion, rules_block_in_work, values, terms, structures |
| `luminus_rules_typing` | rules | the fourth layer of the rules: `Typed`, `Expected` and the steps, which only it makes, the brackets, the open entries, quote and what may not end (`kernel/`), the rules of memory cells (`cells/`), every other rule of a form (`forms/`), and the driver of a finished term (`finished/`) | rules_use_count, rules_layout, rules_conversion, rules_block_in_work, values, terms, structures |
| `luminus_rules_writer` | rules | the fifth layer of the rules: the solution of an unknown, a proof, the call of the rules over values a proposer asks, whether a lemma states a rule | rules_typing, rules_use_count, rules_layout, rules_conversion, rules_block_in_work, values, terms, structures |
| `luminus_rules` | rules, facade | the top of the rules: the end of a statement and of a block, admission, positivity, copies, crossing to C; the check whole and what the other crates use of the rules; the blocks of a run that stood | rules_writer, rules_typing, rules_use_count, rules_layout, rules_conversion, rules_block_in_work, copies, values, universe_levels, terms, structures |
| `luminus_diagnostics` | base | errors as data, and how one is written | structures |
| `luminus_syntax` | syntax | tokens and the tree of the source | diagnostics, structures |
| `luminus_abstract_syntax` | source | the reduced form of the source, which the checker reads, and where each part of it was written | syntax, structures |
| `luminus_decision_procedures` | solvers | the search that decides a hole | terms, rules, structures |
| `luminus_names` | checker | what a block is read from: the blocks and names of a file, the modules of a run, what a block asks of what is outside it, the roles and their table, and how a declared function runs | abstract_syntax, rules, copies, diagnostics, structures |
| `luminus_checker_state` | checker | the checker over a block, below its other crates: the rules' check and the state's parts side by side, the unknowns, the logs, the parts in work, the lookups, the holder that code of a crate above runs over | names, abstract_syntax, rules, diagnostics, structures |
| `luminus_checker_report` | checker | what the checker says: errors, the printer of core terms, the classes and the count of uses | checker_state, names, abstract_syntax, rules, diagnostics, structures |
| `luminus_checker_asking` | checker | the readers and askers of the rules, what they keep and their view | checker_report, checker_state, names, abstract_syntax, rules, diagnostics, structures |
| `luminus_checker_goals` | checker | what a decider of the search for proofs is given and answers: the goal and its door up to the driver, the answer, what the search keeps and its view | checker_asking, checker_report, checker_state, names, rules, diagnostics, structures |
| `luminus_checker_theories` | checker | the decided theories of the search for proofs: arithmetic, equality, the rules with a condition, the facts of tokens | checker_goals, checker_asking, checker_report, checker_state, names, rules, decision_procedures, diagnostics, structures |
| `luminus_checker_propositions` | checker | the deciders of the propositions about values and memory: contents, `Valid`, the judgments, the disjunctions | checker_theories, checker_goals, checker_asking, checker_report, checker_state, names, rules, diagnostics, structures |
| `luminus_checker_search` | checker | the search for proofs: the driver of the deciders, its table, cases and the report | checker_propositions, checker_theories, checker_goals, checker_asking, checker_report, checker_state, names, abstract_syntax, rules, diagnostics, structures |
| `luminus_checker_tokens` | checker | the search for tokens and the stages, what they keep and their view | checker_search, checker_propositions, checker_goals, checker_asking, checker_report, checker_state, names, abstract_syntax, rules, diagnostics, structures |
| `luminus_checker` | checker, facade | the source into terms: the walk over the source, the top of the checker | checker_tokens, checker_search, checker_goals, checker_asking, checker_report, checker_state, names, abstract_syntax, universe_levels, rules, diagnostics, structures |
| `luminus_cache` | base | bytes under the hash of a question, which no crate uses yet | nothing |
| `luminus_backend` | base | erasure and code: the code form, lowered from the erased copies, and LLVM text with what it tells of each target and the C ABI of each | copies, target, structures |
| `luminus_cli` | run | the program `luminus`, and the driver of `clang` | checker, names, rules, copies, backend, target, abstract_syntax, syntax, diagnostics, structures |

The checker checks: it turns the source into terms, searches and
proposes. The rules decide: each is written once, in `luminus_rules`,
and the checker runs them over the block it writes. That run is the
one check of a block: what the rules typed (`Typed`) and the blocks that
stood (`Admitted`) only the rules make, and nothing walks a block again.
Whoever needs a rule calls it. The rules call nothing above them.

## A block

The unit that passes between crates is the block of `language/theory.md`:
the top-level statements that mention one another through a forward
declaration, or one other top-level statement. A file's blocks are the
strongly connected parts of its mentions, each after those it mentions,
in the order of the statement where each and all it mentions are written. It is
written in a `TermBuilder` and frozen into a `Block`, immutable and shared
by `Arc`. A block names a member of another block through its own table
of imports, which holds that block, so the terms need no table of every
definition: a block reaches all it mentions, from any thread, with no lock.

Two types say how far a block has come. A `Block` is frozen: anyone
freezes one. An `Admitted` is a block that stood, and only the rules
make one, from a check that ended (`luminus_rules`, `ends.rs`): each
statement ended in the rules with the bodies it wrote
(`Check::statement_ends`); where the block ends the rules ran, once,
every judgment it owes there (`Check::block_ends`), which takes the
check and gives back a `Judged`: the check, which no rule writes to
any more and the checker reads to say what was refused (`Reads`), and
what each judgment answered. `Judged::admit` refuses a block where one
refused or where a statement that failed left a member, and otherwise
freezes it and admits it by what the check kept against what the block
states, by lookups and with no walk of the terms (`admitted.rs`). A
block the checker said an error about is refused there too: every error
the checker says passes one door (`Said::say`), which notes it
on what the check lent it (`ErrorsSaid`), and `admit` takes the note
back. A member whose statement failed holds the evidence that its error
was said (`luminus_terms`, `Failed`). A difference or a refutation at a
value stuck on it holds that evidence (`No`, `Differ`, `Refutation`).
Where it would be said, the checker says nothing and notes the evidence
on that same door (`Said::rests_on_failure`), as rustc takes an
`ErrorGuaranteed`. Every block the block imports
stood; what it states it read in a role is the member the rows of its
scope answer, for every row its rules asked; and the levels its check
kept, which the block states from then on, stand with the ranks found
(`luminus_universe_levels`, `LevelsKept::state`); and each lemma it holds that
states a rule of computation is one (Rules of computation). It is admitted before it is
shared, and given back shared. What must read only blocks that stood, as
the backend, takes an `Admitted`. What a block gives the file
(`luminus_names`, `CheckedBlock`) holds the `Admitted` of a block that
stood and reads its block from it; one that did not stand holds its
block bare.

A `type` that nothing binds is its shape (`language/syntax.md`, A `type`
inside another value), and a block is the one object of a shape: each
member is one member of one block, compared by its address. So such a
`type` that mentions no other member of its block is a block of its own,
one in the run for each shape, as Unison names a structural type by the
hash of what it is written of. The checker writes it in the block in
work and freezes it alone once it has its last constructor
(`luminus_terms`, `freeze_group`). The run keeps the first block of each
shape admitted, by its words and the names of its constructors, which
the declaration of each constructor states (`Declaration::Constructor`), beside
the blocks admitted (`Check::shape_apart`). A shape new to the run is
admitted as a block is, by what the check that wrote it kept: its rules
were run as each member was declared (`Check::declare_former`,
`declare_constructor`), what its former owes where a block ends is
judged then, and it states the levels the facts kept so far give its
sites.
From then on the check reads the sort of that `type` as the block of the
shape states it, the `max` of its fields, and nothing asked after makes
it greater (`Check::close_sorts`, `luminus_universe_levels`, `Keeping::close`).
The block that wrote the shape imports its block when it freezes
(`freeze_apart`). No module owns it: a file reads its constructors
through an earlier block of the file or a module below it that writes it
(`Below`), never through a module it does not reach, which may have
written the shape first, and no rank or message reads which module that
is.

## Who runs the rules

The rules are concepts, each a crate, and the state of each is a part
of the one check (`luminus_rules`, `check.rs`, `Check`), which holds
the parts side by side, none inside another:

| Concept | Where | Its part | Its rules |
|---|---|---|---|
| Work | `luminus_rules_block_in_work` | the writer of the block in work, the machine of evaluation, the open entries, and beside them (`WorkKept`) the attempts, the limits, the rows and the rules of computation in force, made with the check | evaluating, the attempts, the entries, the rows |
| Conversion | `luminus_rules_conversion` | `ConversionKept`: the answers of conversion and the walk beside the region, the comparisons and walks in work, the facts about levels | weak head, conversion and what it leaves blocked, the rules of computation, the steps a comparison opens, the reading of numbers, the class, the walk of a type, the judgments, levels |
| The layout | `luminus_rules_layout` | none | `layout(T)` and `rep(T, v)` over conversion's view, which conversion reaches through `Externals`, held in its part; the C type of a value |
| The count | `luminus_rules_use_count` | `CountKept`: the log of the count of uses, where the walk stands, the faults found, what the replays leave, what each body ran, the leans | the log, its replay and the analyses it calls, looks |
| Typing | `luminus_rules_typing` | `TypingKept`: what each binding holds and leans on, the bodies in work and the mentions termination logs, the comparisons owed | every rule of a form, `Typed` and the steps, the brackets, the driver of a finished term, quote |
| The writer | `luminus_rules_writer` | none | the solution of an unknown, a proof, the call of the rules over values, whether a lemma states a rule |
| The check | `luminus_rules` | every part above, and what the statements that ended logged | the end of a statement and of a block, the rules of a declaration, admission, positivity, copies, crossing to C |

Each crate names only the crates of the concepts before it in the
table, so none names one after it. What whoever drives the rules may
call is what is public on the check and on the views it lends: the
rules it runs and the reads that make nothing. What a concept offers
only the rules after it is a trait of its crate that `luminus_rules`
does not re-export, so a driver, which depends on `luminus_rules`
alone, cannot name it.

Each concept is a part and a view of the parts, and forwards nothing:

- A concept's own state is one part (`WorkKept`, `ConversionKept`,
  `CountKept`, `TypingKept`; the writer keeps none) whose fields are
  private to its module, so every write of them is a method of the
  part. A read or a write of that part alone is a method of it, which
  takes the part alone. A part that holds the state of several modules
  holds each as a part of that module, closed, and lends it
  (`ConversionKept::memos_mut`, `CountKept::faults_mut`): the module's
  methods are its only writes. A part with many methods keeps them in
  the files of its module's folder, which read its fields (`log/`). A
  rule of `luminus_rules` is a method of the
  check and names the part it takes by its field (`self.conversion`,
  `self.machine.force(&self.writer, ..)`); a view reaches a part
  through its lender (`HoldsWork::work_kept`, `HoldsCountKept`,
  `HoldsTypingKept`), lent by a shared reference where it only reads.
  A read of one part of another concept is a method of that part
  (`Entries::leaned_decided`), so it is made through `&`; a read a
  concept makes of the parts of work and of its own part alone, which a
  driver makes through `&`, is a method of a trait over the reads of
  those parts (`TypingReads`, `ConversionReads`, `CountReads`, over
  `ReadsWork`), which the check and the views that hold those parts
  have, and a check that ended (`Judged`) has typing's. A write a driver makes of a part (`take_owed`,
  `field_stands_at`) is a method of the view, since the driver holds no
  lender of the part.
- Where whoever drives the rules reads a part, the part lends itself to
  be read by a lender of its own that `luminus_rules` re-exports
  (`ReadsCountKept`), and to be written by one it does not
  (`HoldsCountKept`). A read of the part a driver may make is a public
  method of it; one only the rules make is a method of a trait of its
  module (`LogReadsForRules`), since the driver holds the part by `&`.
- A concept's operations are methods of its view (`Working`,
  `Converting`, `Counting`, `Typing`, `Writing`): a struct of a borrow
  of each part the concept reads, the parts it only reads by a shared
  one, made in O(1) by the lender (`HoldsWork::working`,
  `HoldsConverting::converting`, `HoldsCounting::counting`,
  `HoldsTyping::typing`, `HoldsWriting::writing`) and never stored. The
  views of typing and of the writer borrow every part, since a rule of
  typing reads and marks them all. The check lends each view from its
  fields, and a view lends the views it holds the parts of from its own
  fields (`converting_of`, `counting_of`, `typing_of`, `writing_of`,
  which no driver can name). The check's lenders of typing and of the
  writer name every field, so a part added does not compile until it
  says whether those views, and so the mark of an attempt, hold it.
  A group of a concept's rules that reads fewer parts takes the view of
  those it reads: the open entries' rules that read only the parts of
  work are methods of the view of work (`OpenEntriesForRules` on
  `Working`), and the check of whether a lemma states a rule holds the
  parts of work and conversion's and makes no other (`luminus_rules_writer`,
  `rule_stands.rs`). Code given a view back, as a closure of a rule, is
  written over the view (`&mut Converting<'_, 's>`), not over what lent
  it.
- An operation a driver may call is a public method of the view. One
  that only the concepts after it may call is a method of a trait
  declared beside its body, one for each module (`SitesForRules`), and
  gathered under the crate's `rules_only` (`luminus_rules_conversion::rules_only`,
  `luminus_rules_layout::rules_only`, `luminus_rules_use_count::rules_only`, `luminus_rules_typing::rules_only`), which
  `luminus_rules` does not re-export. A part is made by a function of
  its crate (`new_work`, `ConversionKept::new`, `CountKept::new`,
  `TypingKept::new`), which only the check calls and no driver can
  name.
- A step a rule hands its driver takes the view where it calls a rule
  (`&mut Typing`), and the part it reads where it reads one alone
  (`InAttempt::open`, which reads the attempts, `&WorkKept`). A driver
  lends the view to a step (`asking.answer(&mut check.typing(), ..)`).
- The steps a rule takes are lent opaque (`Layer::steps`, `Steps`), so
  the check and each view are a `Layer` and a `Nesting`.

The traits a driver cannot name are the signature of a nucleus that a client cannot pass, as Andromeda's `nucleus.mli` over
its internal modules and the abstract `thm` of an LCF kernel. What a
rule hands its driver (`Typed`, `Expected`, the steps) has its fields
and its makers private to `luminus_rules_typing`: a crate above has one only
from a rule, and an `Admitted` only `luminus_rules` makes. No concept
names a field of another's part, each part's fields being private to
its crate. Code a concept runs for one after it, as a walk nested on
the stack or a question under another refinement, takes whatever holds
the later one's parts through a trait with a default method (`Nesting`,
`Aside`). Each part marks and takes back its own fields
(`luminus_structures`, `Part`), and the mark of the whole check is one
function over the parts the view of typing holds, which names each
(`WholeMarkForRules`: `mark_whole`, `keep_since`, `back_to`, which only
the rules can name). Two pieces of it read a part beside their own, in
their own order: the open entries are given back through the writer
(`Working::mark`), and the answers beside the region are marked with
the region (`ConversionKept::mark`). An attempt ends in the reverse of
the order it marked. An attempt is a
bracket (`luminus_rules_typing`, `layer.rs`, `attempt`, `commit_if_ok`,
`probe`, `attempts`): one function marks the check and its driver's own
state (`Driver`), runs the driver's code, and keeps or takes back what
it did as the code answers, on every path, as rustc's `commit_if_ok`
and `probe`. The marks live on its frame, and nothing else marks the
check but the end of a block, which keeps one mark until the block is
frozen (`Judged`). So no attempt is left open and none ends out of turn,
and a statement that ends inside one is refused as inside any bracket
(`LeftOpen`). A check holds
the block in work: the writer of the block being written, whose
unknowns are open entries of the check. Every rule writes through that
writer, over one type of value, and a node it is given may exist
already, a term written before (`Fresh`), which the rule reads where a
new node would be written.

The rules run code of whoever drives them only inside a bracket
(`luminus_rules`, `typing/brackets.rs`, `Driver`): a part walked in a record of
its own, a question aside, a statement in front, a walk taken up where
it stood. A bracket is one function of the rules, given the driver and
its code: it opens the bracket, runs the code with the driver, and
closes it, taking what the code answered, so the path that failed is
closed as the one that did not. The driver lends its check to the code
through `Driver`, so the code has its own state beside the check, and
the rules take of what it answers a `Typed`, which only a rule makes,
or nothing. This is how Lean's `MetaM` holds a bracket over `CoreM`
(`withNewMCtxDepth`, a `try` and `finally` in the checker's monad) and
Idris 2's `Core` a `Ref` (`wrapRef`), with the difference that a Rust
error is an answer: the close takes it. Brackets nest by the scopes of
their functions, so none is left open or closed out of turn; a member
settled inside the code of one, where it is still open, is refused in
every build (`Wrong::LeftOpen`). A question the rules ask in the middle of a rule
is a step the driver advances (the reading of a goal's head,
`Check::goal_read`) or data the driver gives (the defaults no rule finds,
the members a verdict leans on, the facts of the walk of a judgment,
whose premises the walk hands back where it reads them, owed). The one
call of the rules is whoever finds the ranks of levels, asked as each
fact comes, since its answer steers the walk where a rule asks whether
two mentions are one: it is handed the facts by a shared reference and
trusted for nothing. It and the proposer's own search whether a lemma
states a rule, which the rules never run, are marked with their reason
(`luminus_tidy`, `handed_code`).

The checker holds the check and its own state side by side
(`Checker`, `luminus_checker_state`, `checker.rs`), which
`check_block` makes, walks the block with, and takes apart once the walk
is done to freeze the check. A function of the checker is given both; a function
of the rules is given the check alone, and reaches nothing of the
checker by its type. Each holder of the checker drives the rules
(`Driver`), so a bracket of the rules hands its code the holder that
opened it; a level of the checker's walk that nests runs on the stack
the check grows (`Nesting::nested`, `Layer::walk_stack`), so one bound holds
over the walks of the rules and the checker's.

Evaluation is no rule, and lives below the rules (`luminus_values`):
the machine is a part of the check (`Check`, `machine`), asked to
evaluate, force or open a value with the block in work beside it
(`self.machine.force(&self.writer, ..)`), and the rules change the
region only through `Values`
(`State::values`): the values the rules make, the refinements they put
in force and end, the answers they keep.
Evaluation reads the block in work through the builder its writer
holds and frozen blocks alike, and calls no rule. What the rules keep
beside the values that lives in a refinement (the pairs found one, the
types found, what a walk found) the region tells of each refinement
that comes or ends and of each move of the position (`Follows`), so no
rule remembers to forget it.

The form of a value is private to `luminus_values`: `Value` is a struct
of 8 bytes over the one list of forms (`ValueForm`), and is built by a
maker of its form (`Value::local`) or `Value::from`. Above that crate a
reader of a value's head reads it settled (`luminus_rules_conversion`,
`weak_head.rs`, `Settled`), which waits where an unknown or a value not
forced stands at the head, or as it stands, through the one door
`Value::as_it_stands`, which settles nothing. rustc refuses any other
read, and the tidy lists each reader through the door with its reason
(`as_it_stands`).

Conversion calls no one. It answers equal, apart, or blocked
(`luminus_rules`, `undecided.rs`): blocked holds the pairs it could not
decide, each a value headed by an unsolved unknown against the other
value, or a pair whose difference read one, with the unknown it waits
on. The two values convert exactly where every pair does, and apart is
given only where nothing read waits on an unknown, so a later solution
never turns a no into a yes. Conversion goes on past a pair it cannot
decide, so a pair apart decides whatever the order of the pairs. Apart
says only that the two differ: it holds no pair, and a comparison that
answers it has caused nothing to be solved. A rule answers a blocked
comparison to its driver as a step (below). A question the checker
asks the rules, a fit or a value applied by the proposer, answers what
it left blocked beside its answer (`Fitted`); a conversion the checker
asks is conversion alone. The rules call no one: the checker
solves from the pairs in one place (`unify.rs`, `undecided`), never the
two values whole, and tells the rules nothing of what came of them. The
rules ask the pairs again themselves; the rule goes on, or the answer
comes, where they are equal, and is refused where one is apart. Where
some are still blocked the walk goes on and the comparison is **owed**
(`luminus_rules`, `owed.rs`): a row of the check, which only conversion
answering equal discharges and an attempt given up takes back. The
checker holds a handle on each row and asks it again once an unknown it
waits on is solved; where the block ends the rules ask every row still
owed once more, and a block with one that is not equal is not admitted.
This is Agda's store of constraints: a definition with a constraint
left unsolved is not accepted. A
check a rule makes of what it derives itself, or a lookup, solves
nothing and is conversion alone. Whoever
needs more than the answer asks for it: where two types differ is the
same comparison, going on past every pair apart, which gives the pairs
blocked beside them (`Check::blocked_beside`). What an answer that two
values differ holds is a type parameter of the answer, so the two are
one text and a caller that asks only the answer pays nothing for it.

Typing is shared in full. A rule of typing owns its steps and its checks
and is given each part by its driver. The driver of a finished term walks a
term written already, as a value written back by quote; the
checker's walks the source. A rule whose premises
depend on the premises before it is a value its driver advances, as a
rule is in Andromeda's nucleus (`luminus_rules`, `call.rs`, whose top
says the pattern: the rule of a call and of a tuple; `parts.rs`: a rule
whose every premise is a part, as `cast`, `ap`, `decided` and the rules
of a cell; `matching.rs`: a `match` and a statement that takes a value
apart). Its first step says what it asks next; the
driver walks that part its own way and answers the step with it; the
rule checks the part and answers its next step, and the last answers
the whole typed. Every rule of typing is such a value (`binders.rs`: a
function type, a tuple type and a function; `sequence.rs`, `join.rs`:
the statements of a sequence, the join point and the label;
`declarations.rs`: a declared type and the body of a definition; `typed.rs`:
a part found where a type is asked). Each value is taken by the method that advances it,
so a driver gives a part only where a step asks it, and once, and has
the result only from the last step. A step whose comparison conversion
leaves blocked answers that it waits, with the pairs and the two types,
having done nothing it must undo: the driver solves what it can from
the pairs, the rules ask them again, and the rule goes on from that
step, the comparison owed where it is still blocked, with nothing
walked again. The rule calls nothing of
its driver, which holds it between two steps. What the rule puts in
force for a part, as the refinement of a branch, the step that asks the
part holds while the driver walks it, and the answer ends; so does a
binder the writer opened, which stays open in the rule across the
driver's walk of what stands under it and closes in its last step, and
each step that asks a part carries what was bound since the step
before. A driver that stops between two steps drops the rule: an
attempt given up takes back the check, the unknowns, the logs and where
the writer stood, and a statement that failed leaves nothing past
itself; what a rule handed out inside it, a part, a step, a sequence
open, a walk kept, a subject, a comparison, is refused where it is
taken (`luminus_rules_block_in_work`, `layer.rs`, `Attempts`; a step and a sequence by
the one wrapper that holds them, `luminus_rules_typing`, `InAttempt`). A rule writes its own node, through the writer of its check,
which holds the builder of the block and gives no one else a term of
it: a node to write, or the term read where it exists (`Fresh`). So
the checker writes no term and types none, and a rule has one
text.

What crosses between a rule and a driver is made by a rule
(`luminus_rules`, `typed.rs`). A part is a `Typed`: its term, its type,
and what the count holds of its walk, which no driver can write. Each
driver walks every part inside `Check::part` or `Check::part_apart`, so a part carries the
record of the events of its walk, and the rule that takes it places the
record where it stands, once, wherever the part was walked: where
nothing is counted, for what its walk owes alone. A part no rule takes
is given up, and its record is read nowhere; one neither taken nor
given up is refused at the replay in every build (`PartDropped`), a
fault of the driver, never a silence. A rule enters the position of a part
before the step that asks it, and a part a rule made with no walk of
its own is taken only in the position it was made in (`Misplaced`); a
part stands twice only where nothing is counted (`Check::again`). The
type a rule asks a part at is an `Expected`, which only a rule makes. A
value written back as a term is quote, which is in the rules and is
reached only by a check that writes; its answer is
typed by the driver of a finished term before a rule takes it, and a comparison
that driver leaves blocked is owed and told to the checker, which asks
it again (`Check::take_owed`). What the checker
searches, the solution of an unknown, it writes through quote too, and
the rules check it against the unknown's type as they give it (Unknowns).

A term is of one of two classes (`luminus_terms`, `inferable.rs`), as an
`ITerm` and a `CTerm` are two types in Löh, McBride and Swierstra's
tutorial implementation of a dependently typed calculus: every term is
checked against a type, and an `Inferable` is one whose type the rules
find from it. A function, a tuple and a sequence with a case whose rest
is the rest of the sequence only check. Where the rules infer a value,
the principal part of an elimination (the function of a call, the value
a field is read of or a statement opens or takes apart, the scrutinee of
a `match`), the family and the proof of an `ap`, the proof of a `cast`
and the parts of a primitive, the builder
takes an `Inferable`, the form read back gives one, and the rule a driver
gives the part to takes a `Typed<Inferable>`. An unknown stands wherever a
term does, so its solution is one too. The one way from a term that only
checks to one that infers is the sequence that binds it with its type and
gives its name, `{ x: T = e; x }`: one function writes it
(`TermBuilder::bound_with_type`), and one rule types it over the term
written, for a part a driver gives where the rules infer
(`Check::with_its_type`, `luminus_rules_writer`). A type stays a term of any
class: the rules check that it is one.

## The checker

The checker reads the source as its reduced form (`luminus_abstract_syntax`,
The source) and what a block is read from in `luminus_names` (the
blocks and names of a file, what a block asks of what is outside it,
the marks, the roles and their table, the operations of numbers). It is
nine crates, lowest first, each depending on those below it alone:
`luminus_checker_state` (the `Checker`, its scope, the unknowns, the
logs, the parts in work and the lookups), `luminus_checker_report`
(what it says), `luminus_checker_asking` (the readers and askers of the
rules), the search for proofs in four (`luminus_checker_goals`, what a
decider is given and answers; `luminus_checker_theories`, the decided
theories; `luminus_checker_propositions`, the propositions about values
and memory; `luminus_checker_search`, the driver),
`luminus_checker_tokens` (the search for tokens and the stages that
fill what a statement left open) and `luminus_checker` (the walk over
the source, the top). What it says is a crate of its own though it
holds no state: it reads the checker alone, and every crate above says
its errors through it, and quotes the source through it, since where a
part was written, its origin, is read by what reports
(`luminus_checker_report`, `written.rs`). The checker's state is parts
side by side, none reached through another: the `Checker`
(`luminus_checker_state`, `checker.rs`), which holds the rules' check
(`rules`) and the state's own parts (the statement in work, the scope,
what was said, the members, the cycles, the unknowns); and one part for
each crate above that keeps something over the block (`AskingKept`,
`SearchKept`, `TokensKept`). The walk's root holds them all beside the
walk's own parts, each in the module of its concept: the statement
walked (`walk/statement.rs`), the walks set aside (`steps.rs`), the
meetings (`meetings/`), the local members and the shapes
(`definitions/local.rs`), the constructors written, the role read, the
fields written, the cells, what a statement and a block owe
(`luminus_checker`,
`walk/root.rs`, `Walking`, which names each). Each part's fields are
private to its module or its crate, which changes them by its methods.
A function is given the part it reads, or the view of its crate, a
struct of `&mut` to the parts its crate reads (`Asking`, `Searching`,
`Tokens`), which whoever holds them lends (`HoldsAsking`,
`HoldsSearching`, `HoldsTokens`), or both: the root lends a view field
by field (`lend!`), so a part of the walk is lent beside it. A function
takes the root where it recurses into the walk (`infer`,
`check_against`) or passes one of the walk's functions on. A call to a
crate below names what it lends. One below
that runs code of a crate above, an attempt or a level that nests, is
generic over the holder given (`luminus_checker_state`, `holder.rs`,
`HoldsChecker`) and hands the code that holder back. Each part marks
its own fields, and the holder an attempt is given marks each part it
holds (`Driver`): the root's mark names every part. A
step woken is taken up by the crate it is a step of, which drains its
own and those below and never one above (`luminus_checker_state`,
`unknowns.rs`, `TakenUpBy`): a comparison or a kind by the askers
(`luminus_checker_asking`, `woken.rs`), the stages by their driver
(`luminus_checker_tokens`, `stages.rs`), a walk by the walk alone, where
a part is walked and where a statement, a block or a definition ends
(`luminus_checker`, `steps.rs`, `drain`). So a reading where a step
stands that keeps a part of a loop's head takes up the comparisons that
woke, and a walk that woke waits for the walk, as Lean's `MetaM`
processes its postponed constraints and only the elaborator's loop
resumes a postponed elaboration. A call the checker writes over
operands, and what a call passes for a binder it leaves out, the fuel,
the token given last or an unknown, are below the walk
(`luminus_checker_tokens`, `called.rs`, `fuel.rs`): the search for
tokens writes its moves through them, and the walk its forms, handing
its own walk of an operand that is a part of the source to the call it
writes, as the rules' driver hands a rule each part. The value of a type
with every entry left out is built there too (`built`), for a block
with no value and for a type the search answers by building it. The
roles the deciders of the search answer are data the walk gives where
it makes the checker (`Members::decided`). How two addresses stand
to each other is the search for tokens' (`luminus_checker_tokens`,
`relation.rs`).

The search for tokens is folders by concept: the calls it writes
(`call/`), the search of a request and its candidates (`search/`), the
moves and the cuts and mends of a token (`moves/`, with `mend/`), and
what waits and the stages (`waits/`). The driver of a call and the
driver of stages run the search again, a call's binders given last once
its other arguments are walked and a request taken up at an end; both
reach it through one door of two function pointers the search sets
where the crate's part is made (`view.rs`, `SearchAbove`), so neither
driver calls the search by its name. The one recursion the crate keeps
is the search through its mends: a token found inside another, cut or
mended to the request, is found again (`search/`, `find`, `chosen`;
`moves/mend/`).

A step that waits on an unknown names what its crate keeps by an index
(`luminus_checker_state`, `unknowns.rs`, `Waits::Walk`,
`Waits::Tokens`): the walk keeps its walks, and the search for tokens
its steps and the tokens its requests claimed, each marked and taken
back with its part. The parts in work around the walk are a stack of
frames for each crate that keeps them (`luminus_checker_state`,
`context.rs`): a part kept by several crates pushes a frame on each, and
a walk that goes elsewhere sets aside what each part does not stand in
there (`HoldsChecker::set_aside`). What the walk stands under in its statement,
the names bound to modules and what `self` and `Self` name, is a
version of its own for each change, and an unknown holds where it was
made by that version (`luminus_checker_state`, `checker.rs`,
`Surrounding`); a walk that names another for its own extent puts back
the version that stood (`luminus_structures`, `setting.rs`).

What a crate offers only the crates above it is public in it, and
`luminus_checker` shows the command what it calls and no more
(`check_block`, `dump_core`, `MAIN`, `is_start`): the
command depends on it alone, so it names nothing of a layer below.

## A call

The rules are shown every argument of a call and search for none. What
a call of the source leaves out, the checker finds and writes. The
rule of a call asks its driver each binder, with its type under the
arguments before it and its default as a value there; the checker's
driver (`luminus_checker`, `entries.rs`, `driven`) answers the entry
the source writes, or an unknown for a binder left out. The entries of a call, a constructor, a tuple, a lambda and a
pattern are read against the binders in one place: by name, a bare name
as the binder of its name where the callee is counted, and the rest by
position over the binders that write no default.

A token left out is given last, with the binders left out its type
reads: a variable stands for each while the other arguments are walked,
the rule answers a step there before it asks them again, and the
checker searches for the token at that step, among the tokens no use on the
path spent (`luminus_checker`, `luminus_checker_tokens`), so what a later argument
bound in front gave back is in scope, and so is each move it writes. A
token no candidate answers is built where the module may write its
constructor. Each thing the search does to a token is a move, a call
through an instance of a trait of `memory.lus` at the token's former,
bound in front of the statement (`luminus_checker_tokens`, `moves.rs`):
`split` and `joined` through `Fractional`, `forgotten` through
`Forgettable`, `thawed` and the freeze after it through `Freezable`. The
instance is the one the table holds at the former, or, at a spine head
`r.f`, the field of `r` whose type is the trait at a family headed by
`r.f` (`instance_of`); its binders are the token's arguments but those
its family abstracts, and its premises are decided where the move's
statement ends. A request whose part the deciders cannot compare yet,
because a hypothesis they read waits on an unknown, waits: a statement is
reserved in front for its moves, its binder is the token that statement
will hold, and its moves are written there once the unknown is solved, a
step of the walk taken up at its mark (`luminus_checker_tokens`, `waiting.rs`). It claims its
token, a row of the unknowns taken back with them; a request left to the
end of its statement whose type is not known yet claims what that type
may come to. A later request on the path that a claim could answer
presses it where it stands, the comparisons it waits on asked at last and
then the defaults, and waits on it only if it still holds; so requests at
one token are answered in the order of the source. A reading of what a
path leaves where it meets another (an end of a `match`, a call of a
loop) presses the claims of moves reserved on it the same way, since
their names have no type until the moves are written, and one that still
holds there is LUS2002 for what it waits on. A unit that adds a move adds a trait and its instances,
and calls `moved_through` with a `Held`; the search names no token former
but the rules' cut of an access (`luminus_tidy`, `roles.rs`,
`TOKEN_ROLES`). An address is a root and its steps, each read by the
rules' one reader (`luminus_rules`, `cells.rs`, `address_step`):
a field of the record of a constructor (`FieldAt`: a record is the case
of its one constructor, a variant in a cell that of the one its token
states), a range, a cell, a view of a cell of a some-type, and a cell
seen at another type, `retype` (its bytes, a cell over bytes, a narrower
cell). Each kind of step gives its relation to
another (`luminus_checker_asking`, `addresses.rs`), its cut and its mend. A
field step is cut and mended by a rule, since its pieces
are the record's fields, a tuple no declaration states for every record:
an access with its shell, a token of another former that holds its
content through its instance of `Shelled`, with a shell that names its
family, and one that holds none through its instance of `Divisible`,
which takes the shell's place (`divided.rs` of each crate). A range and a
cell are cut and mended by moves, calls through an instance of
`Sliceable` (`moved_through`), whose types a declaration states: the
pieces that tile an address are mended in order of address, each cast
to its cut of the content along decided equality (`luminus_checker_tokens`, `sliced.rs`).
Ranges under a range are read as one step, so a piece has one window
below its array (`addresses.rs`, `read`). So is a cell seen at another
type, through `Reinterpretable` of `bytes.lus`
(`luminus_checker_tokens`, `reinterpreted.rs`): to the bytes, a range of them cut, and from
them to the cell asked, the value `Valid` reads off the bytes proved
where the move is written.
A view is cut and mended by the two moves of a view, one rule (`views.rs`), since no declaration states them for every
some-type: a request at a view takes the access to the cell there, and
one at the cell takes the access at a view of it back
(`luminus_checker_tokens`, `viewed.rs`). A unit that adds a kind of step adds its variant of `AddressStep`, its
relation in `step_relation`, and its cut and its mend in `cut_down` and
the mend. An unknown made for a binder left out
carries what fills it. When its
statement ends, each unknown the statement made that unification left
open is given to the first stage that answers for it, from one list run
by one driver (`stages.rs`, `stages`): the search for a token, the value
of its type where the type has one, the instances and the hypotheses in
scope, the decisions of proofs, then its default. Every unknown of the
statement takes a stage before any takes the next, so every default
comes last; a stage that reads an unknown not solved yet waits on it,
and the driver offers it the list again once it is solved.
A default is the equation of the binder with it, a comparison as any:
where its value reads an unknown the binder's scope cannot write yet,
as a binder of an earlier field that the end of the definition fixes,
it waits on that unknown and is taken up once it is solved.
A stage that a later phase builds has its place there. What no stage
fills stays open until the definition ends, and is then named in the
error.

## A sequence

A block of statements is one term, a sequence: statements that each bind
names for those after them, then a result. Its names are one frame of the
environment, which evaluation, the rule of typing, the checker, quote
and freeze each fill or copy in a loop, so a body costs its statements
and nests no deeper for their number. The rule gives each name a binding:
a local that has a value. It is the local wherever it is mentioned, so a
type that names it holds the name, and it opens to its value where a rule
needs it, as a definition does. A record, which is a tuple type or a
`type` of one constructor, is read by its fields alone: a pattern on one
is a statement that binds a name for each field, a field is a projection,
and conversion has eta for it.

A loop, a function written in a body that calls itself, and the code a
jump goes to are one statement: a join point, a function bound by a
statement of its sequence, typed in the scope around it under its own
name, whose name is never a value (`luminus_rules`, `join.rs`). The
code after a part that jumps out of itself is a label: a join point
whose body is the rest of the same sequence, so a body with a jump in
every statement is one frame, as it is with none. It is
code of the function around it: it reads the locals around it, refined
or bound to values, with nothing closed over, and a value used once it
is given as an argument. Its statement states the binders its calls go
down by, or that it is `unbounded`. A call that does not go down is a
turn that waits where it gives, at the `Obligations` the loop carries, a
wait the library makes of it and of an observation, which the call
spends (`luminus_rules_typing`, `arguments.rs`, `Passed::Waited`); an
observation stands only after the one instruction of an atomic region
(`replay/region.rs`). The checker gives the wait where an observation of
a signal the loop names is in hand (`luminus_checker`, `waits.rs`). A
call that does not go down is a turn of a server loop where it gives, at
an `Effects` the loop carries, what `progressed` gives of the trace that
binder has at the head of the turn, read through the casts of the head,
and the join point carries `Obligations(_, .Nil)` (`luminus_rules_typing`,
`arguments.rs`, `Passed::Progressed`); the type of `progressed`, which
the checker checks at its role, says the turn did an event `Observable`
holds of. The checker gives it where the trace at the head taken off the
trace at the call holds such an event (`luminus_checker`, `servers.rs`).
An evaluated sequence gives its name
a head that opens behind the guard of a list, so nothing holds a cycle.
A write to a local is a new binding of the name; a part that writes a
local bound outside it gives what is read of its writes beside its
value, opened in front of its statement, so a sequence stays flat. A
statement bound in front of another is counted where that one began,
as the rules walk it among the statements of its sequence.

A path ends at the `}` of its block, at an end of a part in work, by a
jump of a loop or by a branch after `else`, and every end is one
function (`luminus_checker`, `path_end.rs`, `closed`): the value is made,
named where anything follows it, then the scope the path leaves closes,
the last bound first, each access a `Frozen` thawed there frozen again
and each cell ended, and only then is the value given. The giver of the
value of a path takes what that function makes and nothing else, so a
way out that closes nothing cannot be written. A statement's end closes
what lives for it by the same close, and a call bound in front is a
statement of its own, so what was thawed for it is frozen again right
after it. A path that ends where nothing is given, a `match` none of
whose branches returns or a value no constructor of which can be built,
is read by the count, which excuses what such a path leaves
(`luminus_rules_use_count`, `replay.rs`, `never_returns`).

Where a statement ends, each index of a token it made that is built over
the index before, as `.Prepend(e, done)` of a trace or
`with_last(items, item)` of an `ArrayList`, is bound to an erased local
with no name, which every later term writes in its place, and every
reader reads the local as the index it stands for. So a chain of N
steps is N names and N nodes. Written out in the type of each later
token it would be N nodes copied into each of up to N types, N² in all.

## Depth

No walk is refused for the depth of the stack of a thread. Evaluation is
a machine whose stack is in the heap (`luminus_values`, `machine.rs`):
a chain of definitions or of bindings that each wait on the one before,
and a function that calls itself and reads the answer, cost an entry of
a few bytes a link, and the steps of the check are their bound. Two
values that both wait are compared in their depth: a side that waits
through a spine of eliminations is opened to its weak head once, each
elimination run once on what its head comes to, and a level found to
wait is not walked to its head again while nothing it read changed. A
spine of calls and projections whose head is a variable or an unknown
waits on that head, which each level holds, so no level walks to it. The
parser, the scan of a file into blocks, freeze and the cycles of
termination loop over stacks of their own, and so does conversion, a
machine whose stack of rests is in the heap and bounded by the bytes of
the check (`luminus_rules_conversion`, `machine.rs`): a value nested a hundred thousand deep through
any of its fields is compared in one loop. Every other walk nests as
what it reads nests, a term, a value or a type, and is a recursion: the
typing rules under both drivers, quote, and a question conversion asks
of another rule that compares again (the class of a type, the type of a
value that waits, a cast opened by its rules, the row of an equality).
Each level of those goes through `Check::nested`,
or the checker's `Checker::nested` on the same stack (`Layer::walk_stack`),
which goes on to a new stack where the one in use is near its end
(`luminus_structures`, `GrowingStack`), up to the bytes `Limits::stack`
allows. So a check starts on any thread, and reserves nothing it does
not reach. A recursion that passes no guard is bounded by construction,
and a mark beside each says its bound (`luminus_tidy`, `bounded`); the
programs are checked again on threads of the smallest stacks, where one
that nests with what it reads overflows.

A structure that holds others of its kind by `Arc`, in a chain as long as
a program, drops them in a loop (`Block`, `Module`, the tree of the
rules), so dropping a chain does not nest.

## Space

The values of a check are indices into the tables of its region, and
the rules hold them in frames nobody can walk. So what is freed inside
a check is what one run of the machine of evaluation made: there the
control and the stack of the machine, the cells the run wrote into
older values and the answers it kept are every root. A collection
marks from them and slides the kept values down in their order
(`luminus_values`, `collect.rs`), while the run goes on and when it
ends. What is older than the run never moves.

A collection alone would free nothing, since the cell of each neutral
holds the next step of its reduction. Two rules make the steps
unreachable. A forced suspension is its value. A neutral whose steps
end at a value that is no neutral, with nothing read that a refinement
gave, has that value for its cell; the steps were a shortcut for
conversion, which makes a step again where it wants one, and what a
rule of computation reads of a value that still waits. A member
mentioned under one reading is one value, so the body of a definition is
held once, and a term in an environment is one value, its suspension,
which a part holds, a rule that asks the term again reads, and the
machine reads where it meets the term at a subject (`luminus_values`,
`machine.rs`, One value of a term). So a value found once is the value
an answer kept of it is keyed by, wherever it is asked again.

A check keeps answers to read again: the pairs conversion found one,
the types it found, what an elimination gives through a spine, that a
neutral waits, what the walk of a type found (`luminus_values`,
`answers.rs`; the rules keep theirs beside the region, in the memos of
conversion, which the region tells of each refinement). Each is kept with what it read that may change, a
refinement, an unknown not solved or the position in the block, and
lives as long as that holds; one that read nothing lasts the check.

So a check holds what its rules made outside the machine, what each
run gave back, and the stack of the run in work: a recursion that is
not a tail call holds its depth while it runs, and nothing follows the
steps taken. `Limits::space` bounds the bytes, asked after a
collection.

## A match

The rules' `match` refines, and nothing is compiled to a recursor. A
`type` states which of its binders are parameters; the rest are indices,
which the result of each constructor fixes. For each constructor the rule
unifies the indices of the type of the scrutinee with those of the
constructor, then the scrutinee with the constructor over its fields, by
rules tried in one order over one list: no search, and each step an
equivalence. A constructor that does not fit needs no branch. The branch
of one that fits is checked with each variable the unification defined
as a binding, in place, for the extent of the branch: nothing is
substituted in the context, and what the check found under a definition
is forgotten when it ends. The rule is a value (`luminus_rules`,
`matching.rs`): the step that asks a branch holds its refinement in
force while the driver walks the branch, and the answer ends it, so a
branch is given only under its own refinement and no refinement outlives
its step. What is left under a branch to be taken up later holds the
refinement the rules found in force where it was left: a walk taken up
(`Later`), a comparison kept (`Comparison`), a question of a kind, an
entry of an unknown, and a part (`Typed`), which a rule takes only where
its refinement is in force. The function of the rules that takes the
work up stands under that refinement again and comes back after
(`Check::resumed`, `Check::where_asked`, `Check::in_scope_of`); a driver
names no refinement to put in force, so no branch's facts hold outside
it. A constructor that fits and has no branch is the step's
refusal, which names it. Both runs of the rules take the same
unification, so the checker writes no proof of it and the rules
trust none. What the unification could not decide is a hypothesis: a
branch binds, after its fields, an erased variable for each equation
left, and the term states the type of each, which the rule checks
against its own equation. So the proofs of block 4 and a binder left out
read what a branch knows as they read any local.

A `match` holds a branch for each constructor that has one and may hold
one for all the others, so it costs its branches whatever the type has.
The branch for the others does not take the value apart: the one use a
`match` makes of a scrutinee used once is that branch's to make, and
where rule 5 asks how many constructors fit, those it stands for are
each asked when the count is replayed.
Where paths meet, at the end of a block, of the branches of a `match` or
at the exits of a loop, the tokens that cross are known once every end
is walked: the first end that falls through fixes them, every other
answers each by the search, and the parts of their types that differ
open, erased fields of the result, or, over a variable, the `match` of
the variable over what each end leaves. So the result is an unknown each
end waits on as a step of the walk, solved when the part is walked, and
each end then gives its value or its tuple where it stood
(`luminus_checker`, `meetings.rs`): no branch is walked twice. Which
part a block ends is read from the walk by the block's node, never from
the type it is checked against (`writes.rs`, `hand_on`). A rule that
reads the result before its ends are walked, a `cast` or a join point
that takes no value used once, decides the meeting first, with nothing
crossing.

The head of a loop, where its entry and its calls meet, is the same
rule over paths the body has not reached yet (`luminus_checker`,
`luminus_checker_asking`, `heads.rs`). Each argument of the type of a value carried with parts is
an unknown made outside the join point, a function of its written
variables and of one erased binder that holds a field for each part. The
body is walked once; each call records the token that answers each value
carried and waits on the head as a step of the walk (`Step::Turn`). Once
the body is walked each part is decided over the paths by simultaneous
rounds, kept, following a written variable, or opened to its field, and
each call is made where it stood with what its path recorded, which the
rules check against the join point's telescope as any call. A step
that takes a value apart where it stands, as a read of a cell does, cannot
wait for that: a part its reading rests on is kept there, and a call
that changes it does not fit. Such a step reads through one door,
`heads::where_it_stands`, which takes what the reading rested on from
the rules' record of what a reading met (`Check::rested_on`), or from
the unknown a reading refused for. A rule whose premises
are parts, the cut, the mend and the address of a field among them,
reads each part before it takes it, writing nothing, and where that
reading meets an unknown the step rests (`PartStep::Rests`): its one
driver keeps through the door what the reading met and asks again
(`luminus_checker_asking`, `parts.rs`). A token whose address starts from a
part not decided is kept by the search under no root
(`addresses::Root::Waiting`) and read only where a search at an address
compares with it, so an address no step reads stays open to the
decision. A
comparison as it stands is the door itself: the rules answer equal,
apart, or the unknowns it waits on (`AsItStands`), and the checker's
`converts_where_it_stands` keeps a part those reach and compares again, so
no step takes a part not decided for one apart; a meeting, a head's
decision and the reading of a goal, where a part that differs opens or
proves less, ask `converts_with_parts_open`. A part
is solved by no solution that makes an unknown beside it
(`Restricts::Nothing`). The exits of the loop are a meeting of their own,
decided after the head.

A `match` on an address takes apart the value in the cell where it
lies: its scrutinee is that value read for its tag through the access or
the shell at the cell, which it looks at and does not take
(`luminus_rules`, `tags.rs`, `Primitive::Tag`; `luminus_checker`,
`tags.rs`), so each branch refines the value and the access with it, and
the count reads the `match` as one that looks at a tag in the cell.

A `match` and a binding by a pattern are one eliminator of the core, a
case (`luminus_terms`, `Case`), with a motive and a branch for each
constructor it names. A `match` is a case with no rest, a form of its
own; a binding is a statement of a sequence, a case whose rest, the
branch of its pattern's constructor, is the rest of its sequence, the
other constructors going to branches of their own, so a block of such
statements is one frame. A sequence ends in its result, so a case with
no rest is never among its statements. A case that waits is one value
(`Elimination::Case`), its sequence stopped at it or its `match`, and
two are compared by one rule, whichever they were written as.

The checker writes the rows of the source as that one level of
constructors: a tree that splits the first place in reading order where
the first row has a constructor, the rows that test nothing there going
to the default branch. The motive is the type expected, since a variable
is refined where it stands; for a scrutinee that is no variable, each
value of that type that converts with the scrutinee is written as the
motive's binder. An unknown made before a branch is not solved inside it
with what only the branch knows, and work left under a branch is taken
up under it. A binding whose pattern has sides is the `match` of its
sides, each giving the tuple of the names it bound, and a statement that
opens the tuple, so the rest of the block is read once.

Some value of a type is a tuple type, and positivity is one read of the
value of each field of the types of a block.

## Propositions and equality

Conversion is untyped, and three of its rules ask what a value is of:
two proofs of one proposition are one, two tokens of one type are one,
and a type of one value has eta. The first two are answered with no
type found. The class of a type says whether it is a proposition or a
token; a variable has the class of its type, a member states whether it
gives a proof, and a neutral holds one bit that says each of its
eliminations is a call or a projection. So two proofs are told in O(1),
before either is opened, and no proof term is walked or unfolded. The
type of a value that waits is found only where the answer would
otherwise be that two values differ, and kept.

The names the rules know, `Equal` among them, are members of ordinary
blocks. A block states which of its members they are, and the rules
check the shape each rule reads, so no table of the run holds them.

`Equal(T, a, b)` stays that former as a value, and a `match` on a proof
of it refines as on any `type` with an index. What it stands for by the
head of `T` is found where a rule needs it: conversion at two types that
would differ, and the rules of a call, a function, a tuple and a field
on a proof, which get a telescope that gives the types of the row. A
`cast` is a term the checker writes and a neutral as a value. It
computes by the heads of its two types and on its value, never on its
proof, and it is its value between two types that convert. Those rules
compare, so they stand with conversion and not with evaluation: reading
the head of a value opens a cast, and evaluating a term does not. The
checker writes one where a `match` on a proof of `Equal` gives data,
and wherever a part meets a type expected that it does not fit
(`checked::checked`, the one place they meet): where the two types
are one function, any function, at arguments that a proof in scope or a
decider shows equal, the part is cast along each pair, with the family
the type with a variable at the place of the pair. Where the two hold
unknowns, the cast first asks where they differ and solves the pairs
blocked beside the pairs apart, all of them or none, so what it casts
along does not follow the order of the pairs.

## Modules

A file is a module, and a module is never a term. The language lets one
stand only on the right of a definition or of a pattern and at the head
of a path, so every path through a module is resolved where it is
written, to the member it ends in, and the rules are shown a mention of
that member: it sees finished blocks and nothing to resolve. A
definition whose value is nothing but such a path binds its name to the
module or to the member itself, at the top level and in a block, so a
type exported again is the same member and nothing unfolds.

A file that is checked is a `Module` (`luminus_names`, `names.rs`):
its names, each with whether it is `public` and what it stands for, the
constructors of its types, and its rules of computation. It is frozen
and shared by `Arc`. A file that reaches it copies nothing: a field is
one lookup, and the names of the prelude are looked up in the prelude's
module, last, wherever a file binds none. `Program` is the scope outside
every file: the roots, what each path written reaches, each module, and
the module of each block by the address of the block, which is how a
type that reached a file by computation is told to be another module's.

The modules a file reaches are known from its syntax alone: a path whose
head is a root that no local, and no statement of the top level before
it, hides. So the graph is read before anything is checked_block
(`luminus_cli`, `sources.rs`), a wave of files at a time, and a module
is loaded when first reached. The order of a run is by height, the
longest chain of modules below a module, then by path (`order.rs`): the
modules of one height reach none of each other and are checked_block at
the same time, each reading the frozen modules below it with no lock.

Names, paths and visibility are the checker's, and the rules check
nothing of them. Visibility says what a source may name, and the rules
never see the source: a type found by unfolding a `public` function of
another module is written back with the private members it computes to,
so a rule on mentions would refuse valid blocks. What
`language/tokens.md` promises of a private constructor, that every
value of the type comes out of a function of its module, therefore
rests on the checker: on one lookup that every way of writing a
constructor goes through (`Checker::may_write`), on the one that
reads a name of another module (`Module::field`), and on the search for
tokens asking the first before it builds or opens a value.

What a block asks of what is outside it, beside the names it looks up
in a module and the parts of members the rules read, has one function
for each question (`luminus_names`, `outside.rs`): a name of the
file, a path, a root, a role, an instance at a slot the checker asks
the table, the constructors of a `type` and the symbol of an external.
The checker asks through it.

## Rules of computation

A rule of computation is the type of its lemma and is stored nowhere
else. The rules in force somewhere are a persistent map from the head of
a left side to a tree of the left sides on it, keyed by the address of a
block and a member, so a version of it is a value: the names of a file
hold the rules of the lemmas of the blocks before, in the order the
blocks of the file stand in, and a block is checked_block under that version
whatever order a run takes. A rule is stated in the file of the head of
its left side, so the rules on a head of another module are those of
that module, whole: the program keeps them by the address of each block
of the module, and a check is given the rules of its file and that map
before a rule runs (`InForce`), and finds the rules on a head by its
block. Nothing is merged for a file that reaches many modules.

A call that is stuck is read by a rule where the head of a value is read
and where conversion opens it; evaluation fires none. The tree proposes a
rule and the values of its parameters. The call is then compared with the
left side at those values, and is the right side there: a reading rests
on conversion and on the lemma. The two sides are read under a mention of
the lemma, which the block in work states, so the lemma is an import as
any member, its levels are those of one mention, and the rules read the
rules a block states and no other. A block mentions only blocks admitted
before it, so no rule is read inside the block of its lemma.

The rules check nothing of what keeps conversion a decision: that a
rule ends, that its critical pairs with the other rules join and that it
joins the definitions are asked where the block of the lemma is
admitted (`luminus_rules`, `rule_stands.rs`, `Lemmas`), with the rules
in scope and the order of the definitions, which no block holds and the
checker gives as data: a block whose lemma states no rule does not
stand, so no block stands over it. The rules of a
file keep, beside the trees, the statuses under which each of its rules
ends, so a member has one status in every rule. A set of rules that does
not end reaches the bound of a check, which refuses.

A rule with a condition is in a tree of its own on its head, which
conversion never reads, and no block states one. The two decided
procedures read it (`luminus_checker_theories`, `conditional.rs`) over the
nodes of a congruence closure: the tree proposes the values of the
parameters its left side names, reading at each position it names a
call every member of the class there (`Check::conditional_matches`
with `Classes`, E-matching), each condition is a part of the goal,
and the instance is the lemma at those values and at the proofs, a
hypothesis the rules type as any call, given to the closure as an
equation. Each instance is tried once for its rule and the classes it
binds, in rounds until none is new. A condition is decided over the
hypotheses: no question asked under a condition makes instances, which
the rounds of the goal make once. One that has a decision is asked of
the procedures alone, and where they neither prove nor refute it the
goal is split on its decision (`cases.rs`), the branches asked with
their rounds and their cases, as DPLL(T) splits on a literal the theory
leaves open; one with none is asked of the whole driver.

## Numbers

A number, a closed number more than a value, and a list are each one
node of the term that states its type (`luminus_terms`: `Number`,
`Offset`, `List`), and one kind of value of the rules: a closed
`Natural` in binary, a closed number more than a value that is no
number, an integer of a fixed type as a sign and a magnitude, a list as
a run of values. So a numeral costs its bits to read, to hold, to
compare and to add, a list of a million items is one node walked by a
loop, and nothing costs the value of a number.

`Natural`, `Integer`, `List`, `Sign`, `Width` and `FixedInteger` are
types of the library, and the functions the rules compute in binary
are definitions of the library by recursion. A block states which
member is which, as it does for `Equal`, and the rules check each
statement: the shape of a type, and for a function the equations that
define it on `.Zero` and `.Successor`, by conversion on variables with
nothing computed in binary. What is trusted is that the routines of
`luminus_structures::natural` compute the functions of arithmetic
(`luminus_values`, `numbers.rs`, gives the argument). One function
reads a number or a list as the constructor it stands for, for a
`match`, the unification of indices, a row of `Equal`, a `cast` and a
rule of computation; a number written in the left side of a rule is one
position of it.

Conversion reads two values with an arithmetic head as linear forms
(`luminus_rules_conversion`, `reader.rs`, `linear_one`). Two integers of a fixed type are equal where their
numbers are. The type is declared before the members that read its
numbers, so no statement of its block can name them: the block in work
states the member it read, as it states a rule of computation.

The checker types a literal by the type expected of it. Where that
type is an unknown the literal waits, and when its definition ends it
is of the `Natural`, or of the `Integer` below zero, where nothing
runs, and LUS2002 where code runs. An operator is a role, by one
table (`luminus_checker`, `operation.rs`), and the call is written
as any call.

## Decided holes

A `_` whose type is a goal is decided at the end of its statement by
one driver (`luminus_checker_search`, `driver.rs`): a decider is chosen by
the role of the goal's head, read a step at a time, and answers with a
proof, a failure, not its goal, or the unknown it waits on; a goal no
procedure takes, looked for in scope, is a hypothesis of its type, as
the stage of a proposition left out answers a hole of the statement. The driver
stands where the hole was made, opens a function type into hypotheses,
writes the proof through one writer of the rules (`proof.rs`, whose
`ProofPart` holds a `decided` term too), keeps a wait, asks a
contradiction in scope where the goal was not proved, then splits it by
cases on what it waits on (`cases.rs`), and reports. A proof is found as
parts and written once, at the hole: a branch of a proof by cases, and a
part of a goal, are goals with the hypotheses they hold, never holes. A
goal is an `Expected` (`Check::as_type`), and every value a decider
builds a goal or a proof from is made by the rule of a call over values
(`luminus_rules`, `writer/applied.rs`): each value fitted to its binder,
so a goal of the wrong type is refused where it is made, with both
types, and no rule-less builder of values is the checker's. The
deciders are each in the module of what they decide: the arithmetic
(`decided.rs`), decided equality (`equality/`), the judgments
(`judgment.rs`), `Full` and `Filled` (`contents.rs`), `Valid` and
`Kept` (`valid/`), a disjunction (`disjunction.rs`), one constructor
(`one_constructor.rs`) and a contradiction in scope
(`contradiction.rs`). A decider is given a goal (`goal.rs`) and gives an
answer (`answer.rs`), and the driver alone names the deciders, through
the table of the roles they answer (`table.rs`). The search is a
recursion at its top: a decider asks a part of its goal back of the
driver, and the closure of decided equality asks the arithmetic a goal
from the hypotheses it gives. Both go through one door, two function
pointers the driver sets where the search's part is made and a decider
reads through that part (`goal.rs`, `DriverAbove`), so no module of a
decider names the driver. A decider is a module and a line of the
table.

A goal of arithmetic is decided so (`decided.rs`). Three crates share the work, each
once. The rules read the goal and the types of the hypotheses into a
problem (`luminus_rules_conversion`, `reader.rs`): unknowns, facts, differences and
guarded facts (`luminus_terms`, `arithmetic.rs`). `luminus_decision_procedures`
searches it with a simplex and gives a certificate. The rules check
the certificate by adding and multiplying integers (`certificate.rs`),
and every step must be read: an end reaches it through the facts each
step reads. The searcher cuts its certificate to the steps the rules'
check reads (`luminus_rules`, `reach`; `luminus_decision_procedures`, `cut`), so the
rule that checks a certificate is the one that trims it.
The checker runs the reading to search and the rule of a decided term
runs it to check, so nothing of a reading is stored in a term and the
two cannot read two problems. A closed number is read as what it
computes to, whatever was computed before, for the same reason. Two
atoms that convert are one unknown: a reading finds a new atom by its
shape, then compares it by conversion with the atoms of its key alone
(`luminus_rules_conversion`, `atom_keys.rs`), a number two atoms that convert
share, so the problem is the one a comparison with every atom gives. To
search, a question holds one reading open (`luminus_checker_theories`,
`held.rs`): each hypothesis read once, what the checker states of each
atom read once, and each goal, and each pair of numbers the closure asks
of, stated after a mark and taken back, as an incremental solver pushes
and pops. The hypotheses a goal is given stay read for the next goal of
the outermost question, which reads only those after the prefix the two
share (`luminus_checker_goals`, `hypotheses_read.rs`), so a level of the
search reads the one hypothesis it adds; an attempt given up drops them; a pair is first looked at in a solution of the problem kept
while the problem does not change. The certificate of a goal refuted is
then found again over the hypotheses it names: the checker writes the
goal of the term over them, typed as the rule types it
(`luminus_rules_writer`, `Check::closed_goal`), and searches what the rule
reads of that goal (`luminus_rules_typing`, `decided_reading`), the one
reading of a decided hole. The term holds that goal, so its certificate
is over the problem the rule checks, whatever the scope read.

The hole is a `decided` term, closed, applied at its site: its goal is
a function type of a binder for each local it reads and one for each
hypothesis the certificate names, at the type the reading read it at,
to what it proves; the term says how many binders are locals, and holds
its certificate. The hole is that term applied to the locals and to the
hypotheses, which the rule of a call checks at the binders, as any
arguments. The rules type the goal where no local is visible, so a
decided term that reads its scope cannot stand, and reads the problem
over the goal's own variables: a value given at the site to a local the
proof was read over, as a call of a signature that holds one gives its
binders, reaches only what it is applied to, never the problem the
certificate refutes. A hypothesis no step read names, a fact of a
judgment no part of its walk is first answered by, and a `respects` a
`match` owes none of are refused (`luminus_rules`, `asked.rs`), so a
term says no more than was checked. A local with a value (a binding, or
a variable a branch defined) that is no proof is no binder: it is
written where it is mentioned as its value, so the closed term reads
what the site reads. A proof is read by its type alone and stays a
binder. As a value it is a proof nothing opens, so two decided holes
with one goal are one value. What a reading reads beside the terms, the
rules of computation and the instances of the table, is stated by the
block the term stands in, so a writer that writes a decided term into
another block reads it there (`writer/quote.rs`, `decided_reads`). A function of
numbers the reading reads by its rule is stated by the block, one role
whatever its number system (`Known::Operation`), and the rules check
the statement: by the equations of the `Natural`, by the reading at each
run of constructors of its operands, or by the body of a fraction type
(`known.rs`, `stated_operation`).

A hole of `Equal` at any type, or one the arithmetic does not refute,
is decided by the congruence closure of the equations in scope
(`luminus_checker_theories`, `equality/`). The checker reads the goal and
the hypotheses into nodes, `luminus_decision_procedures` closes them and explains
what it found (`closure.rs`), and the explanation is written as a term
of the lemmas of the prelude, one statement for each step, which the
rules write and type where the hole stands (`luminus_rules`,
`proof.rs`). Nothing of the closure is trusted: the rules type the
proof as any term, and taking constructors apart,
two constructors that meet and a value that is its own part are each a
rule it has already, the rows of `Equal` and the unification of a
`match`.

## Traits and instances

A trait is a `type`, and an instance a value of it, given as a key.
Two instances at one type are two values, and a call that names one runs
that one. A binder of a trait left out takes the instance of the table
(`language/tokens.md`, The table of instances): the declaration written
`#[instance]` at the slot of the trait and the former at the head of the
type, or of the body of a family of types, as `Fractional` of a token as a
function of its part (`Check::family_head`). The table is the checker's (`luminus_checker`,
`luminus_checker_asking`, `instances.rs`). Each module holds the instances it declares by slot, and
only the module of the trait or of the former may declare one, so a slot
is read in at most two modules and coherence needs no check across the
run. An operator is the member the field of the instance of its trait
holds at the former of its operands, read from the instance admitted and
kept for the run, and the field of the instance itself where it calls no
member of its own, as a default the trait writes; so is a call of the function of an operation on its
operands alone, `Less(a, b)` being `a < b`. An instance counts from its
statement on, as a name does, so the blocks of a file are found from its
syntax before any type. An instance is given at the
end of the statement of the binder, after unification and before a
default, and at the end of the definition where the head was open then;
the block states it as the argument of the key, and the rules check it
as it checks any key: of its type, closed, computed. So the rules hold
no table and searches nothing, and two fillings at one type are one
term, which phase 27 compiles once. What a key's argument is asked, that it holds no action
where the callee's type calls through it, is asked at the replay of the
count where the argument was filled later (`log.rs`, `CalledThrough`).

Every member of the library the compiler reads plays a role, which its
declaration states (`#[role(name)]`, `language/library.md`, Roles). A
role is a variant of one enum, `Role`, looked up in one place
(`luminus_checker_state`, `roles.rs`), which the tidy guards: no name
of a scope is searched, so a file that binds the role's name to
something else changes no role. The run knows the one declaration of
each role from the syntax before it checks anything, and loads every
module of roles; each module keeps the roles its blocks play. What the
compiler reads of a role is written once, in its row of the table
(`luminus_names`, `role_table.rs`, `roles!`), and each reader asks the
row. A declaration is checked where it plays its role, by each reader
its row gives it: a `Known` by its rule when the block states it, a
role the checker writes into terms against the type it writes it at,
source text whose names are roles (`expected_types.rs`,
`fits_expected`), and the constructors of its type by their names in
their order; a row with none does not compile.

## Classes and the count of uses

The class of a type is found on its value, after substitution: whether a
value of it is in the program and whether it is used once, each yes, no
or not known (`luminus_rules`, `class.rs`). A binder holds its value as
its mark and that class say. The backend erases by the same answer.

A `type` of the block in work has its class with its last constructor.
A class found before that is not final: it is not kept, and what a rule
owes of it is asked when the block ends.

The kind of a function type that states none is found from the classes
of its binders and of its result where the type is written, and the
term holds it: it does not follow what an instance makes of the result,
since a field of that type holds a code address or none whatever the
value. Where a class it reads waits on an unknown, or is of a `type`
that lacks constructors, an unknown of whoever writes the block stands
for the kind in the term. The first is found when the unknown it waits
on is solved, and what read the kind meanwhile waited as on any
unknown; a function written against such a type is walked as one that
runs, and the replay of the count reads the kind. The second kinds are
found together when the `type` has its last constructor, from the least
up, so they are the least that agree with the classes; a rule that
branches on one before then waits on its unknown, as on any, and
finding the kinds wakes it. A block is written once. Freezing writes each kind found in its
term, so a frozen block states every kind and the rules read it as
stated.

What a position is has one answer (`luminus_rules_use_count`, `here.rs`, `Here`):
a rule enters the position of each part before it asks for it, and
every reader asks the count where the walk stands, the rules and the
checker alike, as Idris 2 passes the multiplicity of a position to its
elaborator and Agda keeps it in its environment. The log records each
position entered, and the replay makes the same positions from it and
asks the same questions, so the count's verdicts read a position as the
walk did, again where a class or a kind the walk read waited. Each question is its
own field or method: whether anything is counted, whether a type stands
around, how a value given there is held, what code stands there (that
runs, tracked, of a function the checker runs), what the checker
computes around it, whether a call that is no term may stand there. The
checker asks whether a statement stands in front to bind a part into,
which is its own state, only after the rules' answer: where none may
stand the part stays in place and the rules refuse it (rule 6), and
where code stands and no statement takes the part, the checker says it
does not build that form (`luminus_checker`, `bound_in_front.rs`,
`no_statement_takes`). A value the checker finds for a `_` or a binder a
call leaves out is made by the rules (`Typing::found_value`), which
refuse it where the program asks a value, at once where the class is
known and at the replay where it waits, whatever fills it; an unknown
still open where the definition ends is said as that refusal first
(`Counting::found_refused`). Whether a content is full is asked where
nothing runs as where code runs, of the stages (`luminus_checker`,
`cells.rs`, `full_value`).

The count of uses is a log (`log.rs`) and its replay (`replay.rs`): one
engine over the paths, and analyses that each keep their own state, the
count among them. A rule of typing
says where each part it asks for stands, erased, given to a binder, the
result of a function, and logs each local bound and each use; neither
driver counts. One engine replays the log, each event once, in the
order of the source: a use fills the slot of its local, a second use is
refused where it stands, and the branches of a `match` are joined on a
trail of the slots they filled. The rules write the log of the block in
work, and the checker replays each
statement of a sequence of the definition's own once it is finished,
where no attempt is open and every unknown so far is solved, so that no
class it reads waits, and what is left when the definition is whole: a
statement is read where it ends, whatever order its unknowns were solved
in, and the cost of each is its own events. It writes each fault at the
places the walk gave: the use, and the first use or the end of the path
that lacks one.

## Actions

Each definition of a frozen block states whether it is an action, with a
rank (`luminus_terms`, `Acts`). The checker writes it and the rules
check it with no search where the block ends, against the reasons each
statement logged (`luminus_rules`, `ends.rs`, `Check::block_stated`). While a body is typed, the rule of a mention and
the rule of a call log each reason the definition has to be an action, and
the replay of the count keeps those that stand where code runs. A
definition stated no action has no reason that holds; one stated an action
has a reason of its own, or mentions a member of its block stated at a
lower rank, so the set is the least one and no member is an action through
itself (`luminus_rules`, `action.rs`).

The rule of a call answers whether the call is a term. One that is not
gives a new value that only its type speaks of, and that value always has
a name: a rule refuses such a call inside a part it looks at or gives to a
binder. So the checker writes that part as a statement in front of the
statement in work, in the sequence of the block, of the function body or
of the branch around it, and gives the name. A definition that is an
action never unfolds, and nothing else of such a call is ever evaluated.

A checker does not know, while it writes a cycle, which members their
bodies make actions. It reads a member not decided as none, and the rules
say where they leaned on that: the call is bound as a binding whose value
is an unknown until the block ends, so a rule that needs the value waits
on it as on any unknown, and a comparison that still waits when its
statement ends is kept to the end of the block. When the block ends, one
walk over the reasons gives every action and its rank; each such binding
is then a new value or its call, and the comparisons kept are asked
again. Only comparisons wait for the answer, so nothing that runs after
it finds a reason, and the block is written once.

A function written whole as a field of a record, in the value of a
top-level definition, is written as a member of its own, and the field
holds its name: the record is no action whatever the function runs.

A function with no `->` gives the `Unit` the rules know and states that
it runs, so with a binder used once it is the type written `-> Unit`,
and a block with no value is the value of the type expected with every
entry left out.

## Constants and keys

`constant` is a bit of a binder and of a statement of a sequence, not a
term: a binder written `name: constant T` of a function is a key, and a
statement so written binds a constant. `constant e` elsewhere where
code runs is such a statement bound in front of its statement. The value
of a key at a call that is compiled, of a constant, and of a definition
of class `free` at the top level is what the checker computes where it
is written (`luminus_rules`, `constant.rs`). Two questions are
asked of it. That it is closed is read off the log of the count, as
Davies and Pfenning type the term of a box with the ordinary context
emptied: a use there of a local that is a variable of the program is
refused, by a closed bit each slot carries, and a binding is closed
where its value is. That it computes is asked at the replay, where the
unknowns it waited on are solved: its normal form is a value form, or
waits only on a key or a constant of the definition in work, which each
copy of the definition is given. A key is a binder its function's type
calls through, so a call through one is a term. A binder whose type is
a sort or a family of types of a function that runs is a key without
the word. A function a block binds by name that has one is a member of
its own over the locals it closes over (lambda lifting,
`luminus_checker`, `local.rs`): its signature is read once where it
is written, the rule says whether it chooses at compile time,
and the member's declared type is that reading written back with a
binder before its own for each local (`Check::written_over_locals`).

A copy of a definition is keyed by the member and the value forms of
its keys and of its `Type` binders, each read as a structure, equal by
its shape; a function value by the term it was made from and what it
captured, never by its body (phase 27, as Zig keys an instance by its
generic owner and its interned comptime arguments, and rustc by the
value trees of its generic arguments). An instance of a trait is a key
and is compared the same way (phase 15). Within a check a constant
mentioned by name is one neutral, so it is computed once in each check
that reads it; across checks, the record of a computed constant is
keyed by the structure of its closed term (phases 31 and 32).

The copies a program makes are found from every definition that runs
(`luminus_rules`, `copies.rs`): the replay of each definition keeps
each call compiled at value forms of its callee's instance binders, and
when the block ends each such copy is walked with every copy it demands,
each once, at its values, for what it owes: a constant that computes, a
layout for each binder that runs, what crosses to C, and no binder
erased that runs. What stops one is said at the call that chose the
values. No walk meets a cycle that grows: an instance argument that
grows around a cycle of calls is refused first (LUS6004), by the graph
of ECMA-335 II.9.2 over instance binders. A build walks its copies
again, and writes them, in a step of its own once every file of the
run is checked (`luminus_checker`, `build.rs`): a check over an empty
block, from the roots of the root module, `main` and its symbols, with
one work list and one set of copies, so each copy is walked once by
the first root that reaches it, as rustc collects its mono items from
its roots against one set of those visited. What stops a copy there
is said at the root that reached it, naming the copy. Two copies are
one by their member and their values, which no level of a reading
tells apart: code holds no level.

A declared function computes where its result names its value: an
integer of a fixed type and an equation of its number at a closed
number (`equation.rs`). It is read by the shape of its type alone, and
where a rule that compares opens a neutral, through one list of those
steps that `Check::weak_head` and conversion both ask.

## Termination

Each definition of a frozen block states how it ends (`luminus_terms`,
`Termination`): a list of its parameters and of ranks, and the position at
which its cycle of calls was whole. The checker writes it and the
rules check it with no search where the block ends (`ends.rs`). While a
body is typed, the rule of a
mention logs each mention of a definition of the block whose cycle is not
whole, and the rule of a call adds what each argument is of the
parameters of the definition in work: the parameter itself, a piece of
it, or neither, read off the value of the argument. A call inside a cycle
stands where the two lists, compared place by place, come to a place
where the argument is a piece or the rank is lower
(`luminus_rules`, `termination.rs`). A part walked later logs in the
bodies it stood in, which its `Later` names, whatever is in work where
it is taken up; a call it makes of a join point whose calls were checked
since is refused. The parameters are the binders of
the function that is the body: the step that begins the body of a
definition or of a join point makes a value, `AwaitedBody`, which its
driver gives the rule of that one function. No other function, written
back or inside a type, can be given it, so none claims the body. The
binders of a declared type that is a function type as written stand at
the same positions: `AwaitedSignature` is given so to the rule of that
one function type.

A block has a clock, which advances at each declaration, each body and
each cycle closed, and it states where each member was written. A
definition unfolds inside its block only at a position after the one its
cycle was closed at. The rules read it off what the block in work states,
standing after all it wrote, where a cycle the checker closed is stated
(`Check::close_cycle`, which forgets what was found before). So nothing unfolds before it is known to end, and the typing of
a body does not lean on whether its own cycle ends.

A definition states too where its value, or its function's result,
holds what may not end (`language/syntax.md`, In a record): places of
fields, each everything below it or what another definition holds
below a path, a grammar of paths with no bound on their depth
(`luminus_rules`, `holds.rs`). A definition whose whole value holds
some may not end: it never unfolds, and stands nowhere nothing runs
(LUS5003). A part carries what it holds through calls, fields,
constructors, branches and bindings to whoever takes it. The rules check
that each place the body logs is stated: stating more only refuses
more. The checker states what each body logged, and what a
body held of a member of its own cycle when the cycle closes, as a
least fixed point.

The checker closes a cycle when the statement that gives its last body
stands: the strongly connected parts of the definitions still open, each
after those it mentions. It finds the lists of a part one column at a
time: a parameter of one definition, followed back along the calls, which
fixes that of every other; the calls that pass a piece are done, and what
is left is split again, with a rank to tell its parts apart
(`luminus_checker_state`, `termination.rs`).

A part with no lists gets an inferred measure, one order for all of it
(`luminus_checker`, `measure.rs`). The functions of its definitions are
walked again from their source, in a statement made for the part, each
as the body of a definition with a fuel, a last binder `fuel:
Accessible(T, less, m)`; each call leaves the fuel out and is kept where
it stands, and once the bodies are walked the measure is decided at each
call, which passes `fuel.below(m', p)` with `p` a decided term. The
definitions with a fuel close as a cycle that goes down by the fuel, and
each definition becomes its function calling its definition with a fuel
at the fuel of its measure. Those are two ordinary members, checked as
any: the list by pieces, and the measure at each call by the certificate
of its decided term. A loop and a function
in a body are the same part of one, a join point with its fuel from the
start. A part with no measure is LUS5005, a name of its own cycle used
other than as a call LUS5001, and its definitions are left assumed at
their types.

## Universe levels

A level is never written. A sort writes a site, a number of its block,
and a mention of a member of another block writes one too where that
block has a level. Reading a block under a mention reads each of its
sorts at a path: the sites of the mentions on the way, then the site of
the sort. A path is the level a full instance would write at the mention,
named by where it is and made only where a rule reads it, one value of
the region for each path (`luminus_values`, `levels.rs`).

A mention reads of a block what the terms of its members write: their
sorts and mentions, and the paths under those. A site only the check of
a block writes beside its terms, a member it states it read
(`Block::rules`) or a value offered and not written, is the block's
own, as the universes only an opaque proof names are in Rocq: no mention
reads it but through a fact that ties it to a site a term writes. So a
block has a level for its mentions only where a term of a member writes
a site that is no constant (`luminus_terms`, `Levels::has_levels`), and
a mention of a block with none writes no site: two mentions of one
member are then one term.

A site is no part of a structure. A builder writes it in the node of its
mention or of its sort, so that the checker reads a site where it
wrote one. A frozen block holds each structure once and the sites in a
vector beside them: a term of a block is a structure and where its sites
start, and a node holds where those of each child start
(`luminus_terms`, `share.rs`). A body that writes one mention many times
is then one structure and as many sites.

A rule that needs `lower + steps <= upper` asks the check, and so does
the comparison that finds two mentions of one member to be one. Nobody
writes a level, so these facts are no statement that could be wrong:
they are what the rules ask of the terms, derived where they type
(`luminus_rules`, `level.rs`). The check that writes a block keeps each
fact it asks in a `Keeping` of `luminus_universe_levels` (`Check::new`), by the
path of each level and with the block the first site of the path reads,
which is all the facts know of the check: they know no value, no
instance and no rule. A comparison given up takes back what it kept with
the rest of the check (`Keeping::mark`, `back`), and when the block is
admitted the facts are what the block states, by the sites the frozen
block keeps (`luminus_terms`, `Levels`): the facts, the pairs made one,
the sort of each `type` as the `max` of the levels of its fields, and
where each site stands. A block that mentions it reads them by path at a
site.

What can fail is of the whole: the facts together, with those of the
blocks read, must go up a level around no cycle. The evidence is a rank
for each level the block raised, and a path it did not raise has the
rank the block it reads gave it. Finding the ranks is a search, and no
rule makes it: whoever proposes the block hands in who finds them
(`luminus_universe_levels`, `Ranks`, `LeastRanks`), which the check is given with
the facts and asks as each fact comes whether it can stand, since a rule
needs the answer where it asks: two calls of one definition whose
arguments are one are one mention only where their levels can be equal,
and unfold otherwise. The answer steers the walk and is trusted for
nothing. Who finds the ranks reads the facts and writes none, and names
in its own state the levels its search reaches, so the facts a block
states are its rules' whoever found the ranks. Two mentions made one are
one link, kept once and read wherever a level under one is read as the
same path under the other; no fact is kept for it a level at a time.
When the block is admitted the ranks are checked against every fact the
check kept, and each path the block raised against each edge and link
that leaves it; each is a lookup (`luminus_universe_levels`, `check.rs`,
`check_table`, whose top says why that misses no cycle). A table is
stated only where it is checked (`LevelsKept::state`). So the admission
keeps no graph and makes no search, and no step of it passes by
construction. The check writes a site on each sort and on each mention
of a block that has a level. A fact that closes a cycle is LUS2006 at
the place its site was written.

A value a rule writes back (quote) is written at the levels it stands
at: a mention at the site or the path of its reading, a sort at one
level at that level. So the term asks of its levels what was asked of
the value, and is not typed again for them. A sort at a `max`, or steps
above a level, is written at a site of its own with each of those
levels kept at most it (`luminus_rules_conversion`, `Converting::sort_written`):
it stands at least as high as the value, so what its place asks above
it holds of each level of the value.

A `type` that nothing binds is set apart in a block of its own (A
block). Its block states what the facts kept so far give its sites, and
from then on the check reads its sort as that block states it: what is
at most the sort is at most a part that names it as high, or its one
part, and is refused under a `max` of several, as under the sort of any
block read (`luminus_rules`, `level.rs`, `levels_at_most`), so a use of
the shape that asks it to be greater than its fields allow is refused.
While the block in work is written, the shape's members are its own,
and the levels of the shape are one instance of them, sites of the block
in work. So when a block is frozen each site a shape it reaches wrote is
named the path of that site under the one mention of the shape's block
there, or under the mention of it inside another shape the block
mentions, and every other path that reaches the shape is linked to that
one (`luminus_terms`, `Reached`): the facts the check kept of the shape
are stated under its mention, as what the writer's terms need of it. A
level no term of the block reaches is eliminated between the facts into
it and those out of it (`luminus_universe_levels`, `recorded.rs`). The block of a
shape states only what its own terms need: a fact with no end of its
own, between levels of an earlier shape or the lowest, is what the
writer did with that shape, and is dropped. A shape states no rule the
check read: it is one object wherever it is written, and the block that
wrote it states what its check read.

## Unknowns

An unknown belongs to the scope it was made in and is applied to nothing.
Its term says how many binders were opened since, its value holds the
environment it is read in, and its solution is a term of its scope,
written by quoting the other side of a comparison at that depth: the
side as conversion found it, a call as the call, and its weak head only
where the call does not stand in that scope. An unknown
is an open entry of the rules' table (`luminus_rules`, `entries.rs`):
its type and its scope, and the value it is given once, by one function,
which reads what showed the value's type where a rule typed it and
checks the value against the type in the scope where nothing did; a
check that waits on another entry gives nothing until that one is. Freezing
writes each solution in place of its unknown, so a block holds none.
Read in another environment than that of its scope, an unknown is solved
where each binder whose value differs holds a variable met once: the
other side is written with each such variable named as its binder.

What waits on an unknown hangs on a list of that unknown, and solving it
wakes that list and nothing else. An answer a check keeps that more
knowledge may change, that a value waits or the class of a type, hangs
on the unknowns it met in the same way, and solving one drops those
answers and no others (`luminus_values`, `answers.rs`). A comparison that waits is owed
and asked again. Conversion solves none: an unknown is solved from a pair a
blocked answer holds, or the question of where two types differ gives
(`unify.rs`, `undecided`), alone, applied to variables, or inverted,
only where one value fits, and a pair is asked again once what it
waits on is solved. A pair waits only on an unknown not solved, so the
solving ends with the unknowns it can solve and no budget stops it. A step of the walk that reads a type not known yet, a lambda
against the type expected of it, a field of a value, is kept with the
parts it has walked and with where it stood, and an unknown stands for
its term; when it wakes it goes on from that step, in its own scope,
which is entered again in the binders between the two scopes. The log of
the count holds an event where such a part stands and replays the events
of its walk there, so the uses are counted in the order of the source.
A comparison that is tried and given up is rolled back, the region of
values and the solutions together, and no walk is taken up inside one.

A lambda whose binder is of a type of class `tracked` not known yet
waits for the rest of its statement, the search among it, and is walked
where the statement ends; the stages are then asked again. A binder still
of such a type there is the lambda's **environment** (`luminus_checker`,
`luminus_checker`, `environment.rs`; `language/syntax.md`, A lambda's environment): the body
reads each token of the scope around through it, a name reserved in front
of the statement where the token is first used whose part is the field
of the binder, a step that waits on the type. Once the walk of the body is
done, its result whole, the type is solved to the tuple of those tokens
(an end of that type waits on it), and the callee's `kept` is built
field by field where it stood. No name is read: a callee declares
`Kept: tracked Type = _`, `kept: Kept = _` and a function binder that
takes a `Kept`, as `make`, `create` and `spawn` do. Inside a lambda no
token of the scope around is a candidate of the search but through its
environment: the search asks the count which locals the innermost lambda
would capture (`Check::made_outside_lambda`), the rule the count holds.
There is no scheduler: the checker walks the source in order, keeps a
step that waits where it stopped, and runs its stages where a statement
ends. No rule is a task, and no hole is a cell of a store others share.

What waits is one list on each unknown (`luminus_checker_state`,
`unknowns.rs`, `Waits`), each entry kept by the layer that takes it up:

| What waits | What is kept | Where it stands | Taken up by |
|---|---|---|---|
| a comparison owed | the row of the rules | anywhere | the askers |
| the kind of a function type | the question | anywhere | the askers |
| an unknown a stage of its statement could not fill | the unknown | the end of its statement | the stages |
| a part whose head is not known | the step and its parts walked, its place | before its rule begins | the walk |
| a request whose part the deciders cannot compare yet | the token chosen, its moves' place, a claim on the token | where a statement stands in front and no type is around; elsewhere at its binder, with no place | the walk |
| a token read through a lambda's environment, an address viewed at a type not known | the step, its place | anywhere | the walk |

A step of the walk or of the search that waits where code runs and a
statement stands is kept with a **place** (`luminus_checker_tokens`,
`waiting.rs`, `reserve_place`): a statement reserved in front of its
statement, of the tuple type of the step's type and what the place
leaves, opened at once into two names, the first the step's term where
it stood. Taken up, the step is walked in a block that is the value of
that statement, so what it writes in front, a move, a call bound in
front, a constant, stands where its statement stood, in the order of the
source, and the tokens the block leaves are the second name. A step that
ends its path, a call of a loop or an end of a branch whose ends meet,
writes in front of itself, in a block whose value it is. Where nothing
runs a step of the walk has no place, and writes nothing in front: a
placeholder stands for its term. The moves of a request have one wherever
a move is bound in front, which is outside a type where nothing runs too.
A block whose moves run a call that is no term gives a new value, and
the name of the statement has none; what of the step's term stands in
scope is kept on the name's node (`luminus_values`, `LocalNode::known`,
by `luminus_rules_writer`, `settle_reserved`), and a projection of the
name opens to that part by a step of conversion and by every reader
that reads through a binding (`luminus_rules_conversion`, `known.rs`).

Solving an unknown wakes its list and nothing else. What is never woken
is the unknown left open where the definition ends, LUS2002 for the oldest,
where it was made: no step that waited says anything of its own.

A wait of the checker is one value, `Stop::Waits` of the unknown
(`luminus_checker_state`, `checker.rs`, `Stop`), on the error side of the
`Result` every step gives, so `?` passes it up and reading it as "no"
takes naming it. The rules' wait, `Refusal::Stuck`, becomes it where the
checker reads a refusal, in one place (`From<Refusal>`, and
`Reading::decided` for a reader that takes a refusal for "no"). This is
Lean 4's `Exception.postpone`, caught only where `elabTermEnsuringType`
may make a synthetic metavariable, and Agda's `patternViolation`, caught
only by `catchConstraint`. What catches it keeps the work where it
stopped: a step kept on the unknown, an attempt that takes back what a
request wrote and keeps the request in a place
(`luminus_checker_tokens`, `find_among`, `found`, `answered`), the driver
of stages, which keeps a stage that waits. Each place that names a wait,
and each enum that carries one of its own, says why by a mark
(`luminus_tidy`, `waits` and `keeps_wait`). A reader
that goes on past an error says why by the way it reads it, each of which
passes a wait and a bound passed up (`Reading`: a refusal is "no", an
attempt is given up, an error is said and the walk goes on, a message
drops what it cannot word); a method of `Result` that drops an error
whole does not pass `clippy` in the crates of the checker, and a
pattern that does is marked with its reason (`drops_error`).

A step that must have its answer where it stands forces what it waits on
through one driver (`luminus_checker_tokens`, `stages.rs`, `pressed`),
which takes a `Boundary`: a value only the places the text names make,
each by its maker, marked `forces_wait`. The end of a statement (a read
bound in front, a binding by a pattern), the end of a definition (the
measure of a definition that calls itself), where paths meet (an end of a
`match`, the entry, a call and an exit of a loop, an exit of `main`, the
measure of a loop, read over its calls), and a claim a later request
reads (`language/tokens.md`, A request that waits). The unknown is
pressed as its statement's end would press it, the comparisons on it
asked at last and its defaults given, the step asked again; where
pressing fixes nothing it is LUS2002 for that unknown at an end of a
definition and where paths meet, as Lean elaborates with `postpone :=
.no`, and a wait passed up elsewhere. A move whose proof waits makes its
request wait: what the request wrote is taken back and its moves are
kept in a place (`luminus_checker_tokens`, `find_among`), or the proof is
a hole the stages decide where its statement ends (`owed_proof`).

The checker reads a member of another block as it was proposed, and
every such read goes through one function of the rules, which keeps the
part read on the check, each once in the order it was first read, where
the driver asks for it (`Check::keep_reads`): the kind of the member,
its type, its body or its constructors.

## Limits

A limit only refuses: where one is passed, the answer is that the
compiler stopped (LUS9002, or LUS9005 for a `constant`), and no answer
changes with the number. The rules' are the fields of `Limits`
(`luminus_rules`, `run.rs`): the steps of evaluation and of
conversion, the bytes of stack its walks may grow to, the bytes of
values it holds, and the definitions a quote may open one inside
another. A search has its own: the merges of one closure
(`equality/`), and for one goal the driver of deciders asks and every
goal asked while it is, the questions of proof by cases (`cases.rs`)
and the operations of every search of the arithmetic (`decided.rs`),
each operation a term of a pivot weighed by the words of its numbers
(`luminus_decision_procedures`, `simplex.rs`). So what one goal spends is no part of
what another may, and a goal that splits spends one budget for all its
cases.
The attribute `budget(n)` that raises them is read by no stage yet.

No answer depends on how a check runs either. The order in which
conversion unfolds is no rule of the language, so what a search finds,
a certificate or the hypotheses a decided term holds, may differ between
two runs, and an answer may not: the tests check every program again
under each tuning (`Tuning`) and compare what it says.

## The source

`luminus_syntax` turns the text of a file into a `SyntaxTree`: its tokens,
its top-level statements and its syntax errors. `luminus_abstract_syntax` reads
the tree, and the checker reads its reduced form and never the tree: a
`ReducedFile` owns the tree of a file, and makes the nodes of a top-level
statement once, when the statement is first asked for, a flat array in
the order of the nodes of the tree. Each node is read through a form,
whose names, literals, operators and marks are fields: the form the
grammar writes, but where written forms of one meaning are merged into
one, which the checker reads by one path (`luminus_abstract_syntax`,
`CLAUDE.md`): a constructor is one head, with its name or none, and
its entries the call after it; a literal is one form, with its kind; a
function with no body is a function type; a pattern is a binder or
one that takes the value apart by its head, a constructor or a tuple,
or the sides of `p | q`, each with the name `as` gives it; a pattern among the
parameters of a lambda is a parameter of a name nobody wrote, bound to
the pattern at the head of the body; a block that only groups is its
value; a statement `e;` is the binding of `e` to `_`, but a `loop` and a
call or a `break` of a loop. A question asked of a form, as the name an
expression is, what gives it its type or the patterns inside a pattern,
is a method beside its enum, whose `match` names every form; a reader
gives each form a meaning of its own by a `match` that names every
form, or asks the method, so a form added is weighed once in each
method and in each such `match`. Where a node or a name was written is
its origin, a table beside the nodes, which what reports reads: a node
made of a merged form has as its origin the written node it was made
from. The checker groups statements into
the blocks of `language/theory.md` itself, since a cycle of forward
declarations is told by the names its members mention.

A place in the source is a node or a text, a name or a literal, of a
reduced statement, counted from the start of the statement, or, for a
fix, the first token written of a node or the token written before it
(`luminus_names`, `At`). It does not move when text before the statement
changes, and the nodes of a statement whose tokens did not change are the
same bytes. A node or a text means something only in its own statement,
so what is kept past where it was made, as an unknown, a step that waits
or a goal of the stages, holds a `Place`, the number of its statement
beside it, whose parts are private: it is read only with its own
statement (`Place::written_in`, and in the checker
`StatementInWork::written`), and said at as it is (`Where`). What acts
where the walk stands, as a search that writes in front of the statement
in work, takes its node only where the walk stands in its statement
(`StatementInWork::node_in_work`): where the walk stands is a fact of the
run, which no type holds. The origin of a statement gives the bytes of any of its
places in its file, and `luminus_structures::Lines` turns an offset into
a line and a column. So an
error holds a place for as long as it may be kept, and bytes when it is
printed; an edit replaces a range of bytes of the text, and loses nothing
it does not touch, since comments and white space are the bytes between
tokens and never in the tree.

## An error

An error or a warning is a `Diagnostic<Place>` of `luminus_diagnostics`:
a `Code`, a place, a message, notes and the edits of its fix. The codes
are an enum of that crate and are written nowhere else; a code says
whether it is an error or a warning, what it names and the sections of
`language/` that state its rule. A message is a template and the values
it names, so making a diagnostic formats nothing and a program reads
every value by its name.

The place is what the holder of the diagnostic can keep. The parser makes
a `SyntaxError`, a kind and its bytes, and `SyntaxError::diagnostic` gives
the diagnostic over bytes. The checker keeps a place of a reduced
statement. `Diagnostic::map_places` turns either into a `Location`, a file
of the run and bytes in it, and that form is the one sorted into a report,
written as text or as JSON, and fixed: a `FixRound` chooses the fixes
that go together and gives each new text, and `--fix` applies rounds of
them to the files the paths name, each round checked again over a base
of the first check and held against it (`luminus_cli`, `fix.rs`). A term in a message is written
by the checker, which knows what each name resolves to where the error
stands; a diagnostic holds its text.

## A run

`luminus_cli` is a library and the program over it. `Sources` holds the
files of a run, each with its tree and its lines, read and parsed on
every thread: the files the paths name and every file they reach through
the roots, with the graph of what each reaches. `check` takes the
sources and gives a `Report`, the diagnostics in the order a run reports
them, and is where the work of a run is ordered: the modules by height,
those of one height at the same time. A file on a cycle, or that reaches
a file that is not checked, is listed and not checked_block. A file is
grouped into its blocks; each block is checked_block after those it
mentions, frozen, and admitted on the thread that checked_block it, since
the blocks after it read the levels it states. The admissions of the
threads of a run admit into one set of blocks (`Admissions`). A frozen
block is final in every part and a cycle of forward declarations is one
block, and so is the stretch from an instance or a role declared ahead to
its definition (`luminus_names`, `blocks.rs`), so nothing that may still
change is admitted. A refusal of the
admission is LUS7001 at the member refused. A run reports what the files
of its paths say, and of a file it reaches only through a root, the errors
a definition of those files rests on, found by a walk through the blocks
that did not stand. No thread of a run is sized: a walk that nests
grows its own stack (Depth). The report of a build holds what the
backend lowers it from (`Build`): the erased copies, the copy of `main`,
and how each declared function the copies call runs, read from the
roles and symbols of its names. What builds a program takes a report
with no error: `build.rs` lowers it, writes its LLVM text, and has
`clang` link it.
The command line is one function, `run`, from the arguments to what is
written and the exit status. A run keeps nothing for the next: each
checks its modules, or takes them from a `Base` checked earlier in the
same process.

The runner of the tests (`luminus_cli/tests/programs.rs`) calls `check`
in its own process for every program of `tests/`, and `check_syntax` for
those of `tests/syntax/`, on every thread, and
compares the report with the marks of the program. No process is started
to check a program and no output is read back, so what is checked once, as the library
is, can be shared by every program. A base within other limits over
another (`Base::within`) takes from it the modules of the roots given,
so a program checked again under a tuning can take the library as its
check as written left it. Every program is given the root
`std` at `library/`, and a program of several files is a folder
(`tests/CLAUDE.md`). A program marked to run is built by `clang` and
run as a process of its own, and what it prints and its exit status
are held against its marks (`runner/ran.rs`).
