# The compiler

- A rule of the language has one implementation, in `luminus_rules`,
  over one type of value. The checker runs it over the block it
  writes, whose unknowns are open entries of the check, and the check
  that writes a block is the one check of it: what the rules typed
  (`Typed`) and the blocks that stood (`Admitted`) only the rules make.
  The rules run code of whoever drives them only inside a bracket, one
  function that closes it on every path and takes back only what a rule
  made. The checker searches and proposes; a rule decides.
- A type that holds an invariant has no public field and no public
  constructor. Only the functions that keep the invariant make a value of
  it.
- Use the structures of `luminus_structures`. A hash map or set is its
  `Map` or `Set`, which iterate in the order of their insertions, so no
  answer follows an order that changes between runs.
- The dependencies between crates are those of `architecture.md`.

## What refuses a principle broken

Each principle of the project's `CLAUDE.md`, How a design is judged, and
what fails in the commit that breaks it: a type, a lint (`clippy.toml`)
or a line of the structure test (`luminus_cli/tests/structure.rs`), or
why nothing can.

- **The right structure, not tuning; the least that is the most
  capable.** Nothing can: whether a structure is the right one is a
  judgement of the design, which a review makes.
- **The general case.** A declaration of the library is named in one
  table, `roles!` (`luminus_names`, `role_table.rs`), and a role's
  expected type is checked at its attribute. Every fact the compiler
  reads of a role is a column of its row, so no reader names the roles
  it answers none for, and a row no reader checks where its role is
  declared does not compile. A constructor of the library
  the rules read or build by its place is read through one table of
  names (`luminus_rules`, `enumerations.rs`), which the role of its type
  checks the library against, and the structure test that each table is
  checked. A constructor's number is a type no literal matches and none
  makes (`luminus_terms`, `ConstructorNumber`), so a rule that reads or
  builds one by a bare number does not compile; its number is read and
  made only by the term and the tables, and a list of a type's
  constructors indexed by a literal fails the structure test
  (`RAW_CONSTRUCTOR_NUMBERS`). What a scan cannot tell is a list taken
  apart by place, `let [a, b] = constructors[..]`, which a review
  refuses. Nothing more can be written: a name compared by hand is a
  string, which a scan cannot tell from a word of the language (`self`,
  `decide`) or an entry of a call a role states.
- **One place for each piece of information.** A table the checker
  keeps across steps is listed with what keeps it (`TABLES`), and an
  answer the rules keep takes what it read, which only the region
  makes (`answers.rs`, `Reads`).
- **One implementation of each thing.** Each question with one answerer
  is a line of `DECIDERS`. The checker writes no term: it depends on
  no builder of terms (`luminus_rules`, `terms`), and has the rules'
  writer only by a shared reference.
- **Equal by its shape.** The checker reads the reduced form of the
  source, whose nodes hold no place in it: where a node or a name was
  written is its origin, a table beside. A crate of the checker that
  depends on the syntax tree fails the structure test
  (`READ_THE_REDUCED_FORM`), and so does a reader of an origin outside
  what reports that is not listed (`ORIGIN_READERS`). A node is counted
  from its statement, so a kept place gives its node only with its own
  statement (`luminus_names`, `Place`, private parts), or where the walk
  stands in that statement, at run time (`node_in_work`). What a type
  cannot refuse: an `At` of another statement's node made where the
  walk stands, since a node does not know its statement. Terms are
  interned by their builder, so equal shapes are one term; a `type` nothing binds is one block for each
  shape (`Admissions::admit_shape`); no map orders anything by an address,
  since every map iterates in the order of insertion (`clippy.toml`).
- **The cost follows what is read.** Every module states its cost at its
  top, or is listed with why it holds no algorithm (`COSTLESS`). Whether
  a count stays within what the module states is read in counts, by a
  program at a size and at twice it where one is written; nothing
  general refuses it.
- **Only what was asked for exists.** Nothing can: whether a thing is
  made before it is read is a property of when code runs, which no type
  or scan reads.
- **Whoever searches leaves evidence.** A frozen block's forms read
  `Never` where an unknown would stand, so no block that stood holds an
  open entry, and no public function of the rules takes code of its
  driver but those listed with their reason (`HANDED_CODE`).
- **Wait in place of doing again.** That two values differ has one maker
  (`No`, private), and so has a decider's refusal (`Failure::refuted`);
  an attempt is a closure and the stages are one driver (`DECIDERS`). A
  step that meets an unknown gives `Stop::Waits`, on the side of a
  `Result` no answer is on, so `?` passes it up; it is kept on the
  unknown with a place in front of its statement (`waiting::reserve_place`)
  or forced by one driver (`stages::pressed`), which takes a `Boundary`
  that only the places the text names make: no error says that a step
  cannot wait. Who may name a wait instead of passing it up, the enums
  that carry one of their own and who makes a boundary are listed with
  their reasons (`WAITS`, `WAITING_ENUMS`, `BOUNDARIES`). A new reader
  that names a wait fails there. One that goes on past an error says
  why by the way it reads it, each of which passes a wait and a bound
  passed up (`luminus_checker_state`, `Reading`, `Answered`): a method
  of `Result` that drops an error whole, and `let _ =` of a result, do
  not pass `clippy` in the crates of the checker (`clippy.toml`, turned
  on at each root), a `Stop` dropped does not compile (`#[must_use]`),
  and a pattern that drops one, `Err(_)`, `let Ok(`, `matches!(_, Ok(`,
  an arm `_` beside an arm `Ok(`, `map_err(|_|`, fails the structure test
  unless listed with its reason (`DROPPED_ERRORS`). What a review still
  refuses: a scan reads no types, so an arm that binds a result whole
  and drops it, `flatten` over results, a tuple pattern with `_` where a
  result stands, and a result read by reference and its owner dropped
  pass; and a step of the rules' layers, which read `Rule<T>`, is not
  scanned.
- **An answer keeps what it depended on.** As above, `Reads` and the
  tables of the checker; a checkpoint names every field it restores,
  so a field added does not compile until it says how it comes back.
  Each mark of a checkpoint is neither `Copy` nor `Clone` and is moved
  into the one call that ends it, `back` or `commit`, so none is ended
  twice; a reading taken back on every path is a closure
  (`HeldReading::aside`).
- **A sequence is a loop over an array.** Every recursion passes a guard
  or is listed with what bounds it (`RECURSIONS`).
- **What is finished does not change.** A frozen `Block` has no method
  that changes it once shared by `Arc`, and a `Telescope` cannot be
  copied.
- **The types carry what a test would guard.** It is how each other
  principle is refused; nothing checks it in itself. A term that only
  checks, a function, a tuple or a sequence that takes a value apart,
  stands where the rules infer only bound with its type: such a place of
  the builder and of the form read back takes an `Inferable`
  (`luminus_terms`, `inferable.rs`), which only the terms make, the rule a
  driver gives such a part to takes a `Typed<Inferable>`, which only the
  rules make (`Check::with_its_type`), and an unknown is solved to one
  (`TermBuilder::solve`), so a writer that forgets does not compile. Who
  reads the class of a term, and who asks the one writer of the binding
  (`TermBuilder::bound_with_type`), fail the structure test unless listed
  with their reason (`DECIDERS`). What a review still refuses: a rule of
  parts whose part comes by the step any part answers, the proof of a
  `cast`, the family and the proof of an `ap` and the parts of a
  primitive, reads the class of the part where it writes it and refuses
  one that only checks, at run time (`Check::here_inferred`); a block read from bytes holds
  what its bytes say, which `infer`
  refuses where it finds a function or a tuple; and a sequence that binds
  a function with its type and calls it, as quote writes a `match` over a
  variable (`match_over_variable`), is written by hand. What whoever
  drives the rules may call is what is public on the layers of `Check`
  and what `luminus_rules` re-exports: what a layer offers only the
  layers above is a trait no driver can name (`<Layer>ForRules`).
  A binder of a function type states whether it takes a value in hand
  (`luminus_terms`, `Binder::in_hand`), and the rule of every call asks
  it of the argument given (`call.rs`), so a decided goal reads a local
  of its site in hand on no driver's word.
  What the count of uses would take on its driver's word
  (`scratchpad/health/count-protocol.md`): the faults of a statement and
  the leans are refused by the end of the block whatever the driver
  says (`BlockEnd::counted`, `leaned`); a subject is taken only in its
  turn, a statement in front of one where something is counted is
  written only from where something is, and a walk's gift is spent
  before its statement ends, each refused at the replay in every build
  (`Misplaced`); what a part holds that may not end, the mark of the
  calls raised and a `Subject`, a `StatementDepth` or a `Later` made
  by hand do not compile (private, or offered through
  `TypedForRules`, `BeganForRules`, `SubjectForRules`,
  `WalkGaveForRules`), nor does a `Later` resumed twice or a depth kept
  for another statement (not `Copy`); a mark inside a type dropped
  with `let _` or forgotten fails the lints (`MarkInside`), and a
  `WalkGave` dropped is refused at the replay. What a review still
  refuses: an explicit `drop` of a `MarkInside`, a `.clone()` of a
  depth or a `Later` given where the original belongs, and a write
  where nothing runs that reaches nothing after it never asked of
  (`may_write`).
  What the admission of a block would take on its driver's word
  (`scratchpad/health/admission-protocol.md`): a body is given to the
  end of its statement only as a `Defined`, which only the rule of a
  body makes, at the type its member declares (`DefiningBody::answer`,
  `Typing::body_at_declared`), so a body under another member does not
  compile and one of another type is refused; the refusal of a
  declaration's class and of a `type`'s class and proposition is kept
  on the check and refuses the block (`BlockEnd::declared`), and a
  statement that failed fails every member it reserved and the block;
  the check lends its driver the one note of the errors said
  (`ErrorsSaid`), which only the rules make and the checker's one door
  of what it says notes (`CheckerState::say`), and `Judged::admit`,
  the one end of a block, refuses where one was said, so a block that
  said an error cannot be admitted by a choice; the admission asks
  each lemma whether it states a rule (`Lemmas`), so no block stands
  over one that does not; the shape of a `type` nothing binds holds
  the names of its constructors (`Declaration::Constructor`), so no
  key a proposer writes makes two shapes one; a row a role of the run
  answers that nothing answers is refused (`RowsInForce::member`,
  `Unanswered`), not read as none; what the attributes of an
  `external` write is read against its type by the rules, which alone
  make what its declaration states (`Check::external_stated`,
  `ExternalStated`), and whether a type is an operation on values is
  the rules' own question; a former reads the type it is declared at
  of its member (`declare_former`); which function is `main` of a
  build is one question (`luminus_checker_state`, `main_of_build`).
  What a review still refuses: the checker's reading of the source
  itself, a polarity or an `operation_on_values` it hands the rules
  that no attribute writes, a name of a constructor it reads wrong,
  an error it does not say, the root module it takes a file for, and
  where it states `#[unfolds_only_when_closed]` (one place,
  `definition.rs`, `defining`), which only makes a definition unfold
  more.
- **A defect that recurs is a defect of the structure.** A method of
  one layer named as another's on the chain of dereference, which a
  call passes over to where it cannot see the first, is refused by the
  structure test (`CHAIN`). A reader that answers for some variants of
  an enum and gives the rest one default, which a variant added later
  takes with no word: in every crate, a `match` names every variant,
  and an arm `_` or a bare binding fails `clippy`
  (`wildcard_enum_match_arm` and `match_wildcard_for_single_variants`,
  turned on once in the workspace's `Cargo.toml` for every crate and
  every target, the tests among them, the second for a default that
  stands for one variant). A default meant
  for every variant to come, as a reader that hands the rest to one
  that names each, says why by an `#[expect]` that covers that `match`
  alone: on the statement or the arm that holds it, or on a function
  that is that `match` (the lint is read at the `match`, not at its
  arm, and an attribute on an item covers every `match` in it). An arm that
  spells out variants names those a line of `DECIDERS` looks for, and
  is listed there. A value headed by a member is read through a
  question written once that names every variant (`luminus_values`,
  `AsItStands::member_applied`, `constructor_applied`, `application`, and
  the same of `Settled`). A constructor applied is a value of its own
  (`luminus_values`, `ConstructedNode`), which only the maker that reads
  the declaration makes (`State::member_at`, `constructed`): the rules
  have no maker of a rigid value, and the shape of a value keeps the
  split (`luminus_typing`, `Shape::Constructed` beside `Shape::Rigid`,
  `Shape::member_applied` for a reader of both alike), so a reader
  reads the node's number, parameters and fields. What a review still
  refuses there: a rigid value of a constructor's mention made by
  `bare` or `rigid_member`, a reader of every member applied alike
  (`AsItStands::application`, `Shape::member_applied`) that reads what kind
  it found, and a reader that asks a declaration whether a member is a
  constructor where the value's shape says it. Each other question
  asked of a value is
  written once beside `Value` in the same way (`AsItStands`; a rule
  asks it of `Settled`, and each reader of a value as it stands is a
  line of `AS_IT_STANDS`): the local it is, the
  neutral, the parts of a sort, the binders of a function type, the
  fields of a tuple type, and how it stands (`Value::blocking`, an enum
  of its groups, which a reader matches naming each); and so is each
  question of the head of a neutral and of what takes it apart (`Head`,
  `Elimination`), of a shape (`luminus_typing`, `Shape`, `HeadShape`,
  `EliminationShape`, `LiteralShape`), of a node (`LiteralNode`,
  `RowNode`), of a form or a statement of a sequence (`luminus_terms`,
  `Form`, `SequenceStatement`) and of a declaration (`Declaration`, and
  `Declaration::giving`, the groups its readers split members by). A
  known name is read by identity, a test that is right to say "no" of a
  name added; how a rule asks for one is one table (`Known::asked_by`),
  and its renaming names every field (`Known::renamed`). A question of
  the head of a type asked of `Settled`, which only `settled_head` and
  `settled_forced` make, with what was opened in its type
  (`luminus_conversion`, `weak_head.rs`), has a third answer, not known
  yet, which `?` passes up, and a `match` on its head (`SettledHead`) has
  no arm for an unknown; a reader of a value as it stands
  (`Value::as_it_stands`) reads an unknown at the head as "no". `if let`,
  `let ... else` and `matches!`, which the lints do not
  read, fail the structure test on those variants outside the module of
  their enum: every variant of `Value`, `Elimination`, `LiteralNode`,
  `RowNode`, `EliminationShape`, `Form`, `SequenceStatement` and
  `Declaration`, read from the enum's declaration, outside the file
  that declares it and the places listed with it, as the crate of
  values and the driver of a finished term, which keeps the patterns of
  forms that name every part (`WHOLE_ENUMS`,
  `the_driver_names_every_part_of_a_form`), and some variants of other
  enums, each a line (`QUESTIONS`). What a review still
  refuses: such a test on another variant or another enum; a `match`
  over an `Option` or a `Result` of an enum, or over a tuple; and a
  variant whose fields an arm refutes, the rest of which a
  `Variant { .. }` takes. A form of the source is read so too: each
  question asked of it is a method beside its enum (`luminus_reduced`,
  `form.rs`), and each enum of the reduced form and each group its
  questions answer with is a line of `QUESTIONS` for every variant, but
  `Head` and `Step`, whose names mean other enums elsewhere and whose
  lines name each variant. Otherwise a review refuses it.
- **A limit only refuses.** Every integer constant is said a bound or
  not (`CONSTANTS`), and the nets of tunings and shortcuts compare each
  report with the check as written.
