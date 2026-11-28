# The rules

The rules of the language, each written once, and the blocks of a run
that stood. Whoever writes a block runs the rules over it as it writes
it (`luminus_checker`), and that run is the one check of the block:
a part a rule typed is a `Typed`, which only a rule makes, and a block
that stood is an `Admitted`, which only the admission of what its check
kept makes (`admitted.rs`). Nothing walks a block again. The rules
search nothing, choose nothing, solve no unknown and fill no hole: they
answer what they are asked, and say where they wait. Three kinds of
thing meet in a check, and each has one place:

- What the rules give of the terms, they derive where they type: the
  type of a term, the class of a type, the count of uses, and the facts
  about universe levels they ask, which nobody writes and which are
  therefore no statement that could be wrong.
- What was chosen or searched for, whoever proposes the block states,
  and the rules check it where it is stated: whether a definition is an
  action and how it ends (`ends.rs`), a name the rules know, the rules
  of computation in force where the block was written, and the ranks
  that show the facts about levels stand together (`level.rs`,
  `check_table`).
- Nothing is made by the rules and then checked by them: a check that
  passes by construction is no check.

Evaluating a term to compare it is part of checking.

It depends on `luminus_terms` and `luminus_structures`. A block freezes
only with no open entry (`Check::freeze`), so a block that stood holds
no unknown, by the type of its forms. `extern` is the only trust
boundary.

The rules know no module, no name and no visibility. It is given
blocks whose mentions are resolved. Whether a source may name a private
member or write a private constructor is checked by the checker,
where the source is read (`compiler/architecture.md`, Modules):
reduction carries private members of one module into the terms of
another, so no rule on mentions could stand here.

## How it is laid out

The crate is two modules. `rules/` is the rules, with the facts about
levels the check keeps, the rules of a declaration (`declarations.rs`)
and the blocks of a run that stood (`admitted.rs`); `writer/` is the
`Writer` of the block in work, the rules that write a term beside the
node of a rule (`writes.rs`), quote, and what a proposer searches for,
the ranks of levels (`ranks.rs`), whether a lemma states a rule
(`rule_stands.rs`), the log of the count as a reader outside the rules
read it (`logged.rs`), and what a search asks of a `match` before it is
written (`search.rs`). The block in work is the check's writer
(`Check::work`).

- The rules are the methods of `Check`, which is not generic over who
  runs them: evaluation (`evaluate.rs`), conversion (`convert.rs`), typing
  and the telescope (`typing.rs`), the rule of a call and of a tuple
  (`call.rs`), the rules that bind binders (`binders.rs`), and the rules
  of a declaration (`declarations.rs`). Each is written once, over one type of
  value. The check runs no code of whoever drives it: around code of
  its driver it gives the mark of a bracket, and the function the mark
  is given back to closes it with what the code answered, so the path
  that failed is closed as the other (`count.rs`, `Bracket`); brackets
  nest, and one left open where the member is settled, or closed out of
  turn, is refused in every build (`Wrong::LeftOpen`). A public function
  that takes code is listed with its reason
  (`luminus_cli/tests/structure.rs`, `HANDED_CODE`). The check holds the block in work (`Writer`), whose
  terms hold the value of each unknown given one (`Read::solution`); who
  runs the rules is
  handed no comparison to solve, and what a rule tells is kept on the
  check, where the driver reads it: the leans (`take_leans`), and a fact
  about levels, which the check keeps once its driver asks it to
  (`facts.rs`).
- Conversion answers equal, apart, or blocked, and calls no one
  (`convert.rs`, `undecided.rs`). Blocked is the pairs it could not
  decide, each with the unknown it waits on and how it was asked; the
  two values convert exactly where every pair does, and conversion goes
  on past a blocked pair, so a pair apart decides in any order. Apart
  says only that the two differ (`No`) and holds no pair. One unknown
  applied to the same values as written converts with itself, whatever
  it is solved to (`compare_heads`). Where two
  types differ is the same comparison going on past every pair apart,
  with the pairs blocked beside them (`Check::blocked_beside`): what an
  answer that two values differ holds is the type parameter of
  `Conversion` (`Difference`), conversion's `No`, which ends a
  conjunction at the first pair apart (`Conversion::ends`), or the
  question's `Beside`. A loop over pairs that must all hold ends at
  `ends`; an alternative tried where a part `differs` drops what the
  part held with it; a spine goes on past a pair apart only where the
  two are of one shape (`spines_compared`); and a question asked inside
  a comparison is conversion's. A pair waits only on an unknown not
  solved (`Check::waiting_on`). A comparison as it stands that solves
  nothing answers its driver the same three (`compared_as_it_stands`,
  `AsItStands`, with the unknowns its pairs wait on); its yes or no,
  `converts_as_it_stands`, is the rules' own, where an unknown is the
  driver's to wait on. A rule that is a value asks a part at a
  type by `has_type_or_waits`, which gives a blocked comparison back as
  its pairs and the two types (`Compared`), and the rule answers its
  driver that it waits (`Waiting`); the driver's answer is told the run
  and refused from the one place a fit refuses (`fitted_after`). A
  question that is no rule, `Check::fits` and the proposer's
  application of values (`applied.rs`, `constructor_fields`,
  `written_back`), answers each comparison it left blocked beside its
  answer (`Fitted`), which comes only from `Fitted::answered`, told what
  came of each: the asker goes on from the pairs as a driver does from
  a step that waits. Conversion alone (`Check::conversion`, and
  `Check::at_last_begins` around it) is what an asker that solves from the
  pairs itself asks, and the whole of a question that solves nothing,
  as the unification of indices, a walk that asks whether it met a type
  again, the lookup of a copy walked before, whether a lemma states a
  rule (`rule_stands.rs`, asked once its statement ends, over types with
  no unknown left), and what a rule checks of a type it read off a part
  against what it derives of its own values (`fits_alone`, `call.rs`). A question that answers yes,
  no or waits inside a comparison, as the marks of two binders, comes
  back as the pair of the turn blocked on what it waits on
  (`answer_of`).
- A rule of typing owns the order of its steps and its checks, and is
  given each part by whoever drives it. The driver of a finished term, `infer`
  and `check`, walks a term written already, as a value written back
  (quote) or a proof a proposer found. A checker's walks the source.
  Every rule whose premises are parts is a value its driver advances
  (`call.rs`, whose top says the pattern): `call` and `tuple`; the rules
  whose every premise is a part (`parts.rs`: `cast`, `ap`, `decided`,
  of `cells.rs` the address of a field, the cut, the mend, a list,
  an array and `sized`, and of `cell_views.rs` the address of a view and
  a move of one); `eliminate` and `take_statement`
  (`matching.rs`); `function_type`, `tuple_type`, `function` and
  `function_of` (`binders.rs`); for sequences `read_type`, `bind_type`
  with `Binding::answer` and `Valued::bound`, `open_statement` and
  `sequence_ends` (`typing.rs`), and `join_begins` and `label_begins`
  (`join.rs`); `declared_type` and `body_of` (`declarations.rs`); and
  `checked` (`typed.rs`). A rule whose premises are parts reads each part
  before it takes it (`Parts::reads`), writing nothing, and hands what it
  read to the step that takes it; where that reading meets an unknown
  not solved, the step rests on it (`PartStep::Rests`), the part held,
  and its driver says what it does, so no step refuses for an unknown in
  what it reads of a part. The rule's method gives its first step, an
  enum of what it asks next or the one struct it always asks first,
  each a value whose method takes it and gives the next step, and the
  last step is the part typed. A step enters the position of the part
  it asks for the count before it is answered, takes the part only once
  its type is the one asked, holds the part where a comparison waits
  (`Waiting`, with the rule's `GoesOn`), and calls nothing of its
  driver. Where a step holds the rule whole, the rule is one box, so a
  step moves an address. `is_sort`, `projection`, `mention` and the
  rules with no part are a method that answers at once.
- `typed.rs` is what crosses between a rule and its driver. A part is a
  `Typed`, which only a rule makes: its term, its type, the environment
  and the binders it was made under, and what the count holds of its
  walk. Each driver walks every part between `Check::part_begins` and
  `part_ends` (the rules' `infer` and `check`, the checker's
  `infer` and `check_against`), so a part carries the record of the events of its
  walk, which the rule that takes it places where it stands
  (`Check::stands`), once, wherever and whenever the part was walked,
  so a part may be held across any closure. A record taken where
  nothing is counted is read there for what its walk owes alone
  (`Event::Part`): an obligation holds wherever a part stands. A part a rule made
  with no walk of its own is taken only in the position it was made in
  (`Check::take`, `Misplaced`), and a part stands twice only where
  nothing is counted (`again`). A part no rule takes is given up
  (`given_up`), and a question a search asks for its answer alone is
  walked aside (`aside_begins`): a record no rule placed is read nowhere. A part read
  and never taken would leave its events counted nowhere while its term
  stands, a fault of the driver, so the replay refuses, in every build,
  a record that holds events and was neither placed nor given up, nor
  walked inside a part given up (`Count::part_dropped`,
  `Wrong::PartDropped`): one pass over the records, each of which knows
  the record it was walked inside and where it stands. A rule that reads
  a part for its value alone takes it all the same: a declared type
  (`DeclaringType::answer`), a hypothesis a branch states
  (`stated_type`), a term written back (`read_back`) and a proof solved
  (`solve_proof`), each where it stands. A statement
  in front takes its part inside the front it stands in, and a walk
  taken up later through `resume`. The type a rule asks a part at is an `Expected`.
  A rule writes its node through the writer of its check, the builder
  of the block in work, or reads the node there where it is written
  already (`Fresh`). `Check::checked` is the rule of a part found where a type is
  asked, and the only one, of one step: where its comparison is
  blocked, it answers that it waits (`Next`), and the driver keeps the
  comparison to ask again, so no run that can wait has a rule that
  refuses there. A part of another type is given back (`Mismatched`)
  for whoever casts, where the two are apart at once or once the driver
  answered (`GoesOn::refused`).
  A fit that refuses answers the two types with its refusal
  (`Refusal::Differs`), and a part given back carries the type asked
  (`Mismatched`), so whoever blames the refusal names them; a refusal
  that leaves an attempt given up is `bare`, since the values the attempt
  made are released.
- A statement of a sequence is written in one place
  (`Sequence::push_written`), each of its terms taken where the sequence
  says the statement stands (`Check::statement_part`): the depth the
  sequence was opened at and its names before it, never where the
  writer stands once the statement's own names are open.
- An unknown is an open entry (`entries.rs`): a row of the check, at
  the index of the unknown, holds its type and the environment of its
  scope, or says it stands for a kind, or that it was made in an attempt
  given up; its depth and its value are the builder's. Each maker of an
  unknown makes its row, and `Check::give_entry` is the one way an entry
  gets its value: it refuses an unknown that is no open entry, a second
  value, a value that reads a binder opened after the entry, and one of
  another type (`Wrong::Given`). What showed the type is given with the
  value (`Showing`): a part a rule typed, or the type a rule gave the term, read in O(1); where nothing did, the driver
  of a finished term checks the term aside in the entry's scope, and a check that
  waits on another entry gives nothing and answers what it waits on. A
  raise makes its entry given at once (`give_part`), of the type of what
  typed its term. The checkpoint takes back the
  values given since and gives up the entries made since. A block that
  stands has no open entry left: the writer leaves a check only through
  `Check::freeze`, which refuses an entry still open, and a block that
  failed gives up what it left open first (`give_up_open`). The scope of an
  entry is its environment: a local the writer binds keeps the level of
  its binder (`Check::bind_local`), and a local is in a scope where the
  value there at its level is the local (`Check::local_level`,
  `scope_within`). An open entry's environment holds a value at each
  level the writer had a binder where it was made, since its solution is
  written over those binders and read in it (`entry_made` refuses
  otherwise): one a rule's written-back value makes under binders the
  rule bound and its driver has not entered holds the rule's locals at
  their levels (`stated_value`, `naming`), as the motive of a `match`
  names its variable. Each entry made is told to the driver with the spot
  and the refinement (`Check::take_made`), not taken back by a
  checkpoint.
- `writer/writes.rs` and `writer/quote.rs` are the rules that write a
  term beside the node of a rule: an unknown, a
  value written back as a term, the statements a sequence binds in front
  of the one in work, and the solution of an unknown. A value written
  back as an operand of a move (`written_operand`) is walked where the
  part stands, so its uses are counted at the binder that takes it, as a
  walk of the finished term counts them. A type written back from values
  (`written_typed`) is read by the driver of a finished term, and a
  comparison it leaves blocked there is handed back
  (`Check::take_handed_back`), the part taken at its type: the rules
  that made the values compared their parts already, and whoever runs
  the rules asks it again. A value is written
  as the term that was checked: a `match` on a variable that a
  computation has since given a value, or that a refinement in force
  makes a constructor, is written as the function of that variable
  called on the value (`match_over_variable`), since its
  branches were typed under the variable refined, and so is the rest of
  a sequence from a statement that takes such a variable apart, at the
  type of the sequence the statement states (`take_over_variable`).
  A call with a variable out of the scope under it is opened, once,
  and the openings one inside another stop at `Limits::unfoldings`
  with `Bound`. The solution of an unknown applied to distinct variables out of its
  scope is the function of them (`solve_to_spine`, `quote_over_spine`),
  each variable written as the binder at its place; where it stands
  applied, the freeze writes the body under the arguments
  (`luminus_terms`, `block.rs`, `redex`). A function type
  read where a function is written is written as the declared type of a
  member of its own over the locals it closes over, a binder before its
  own for each, each local written as its binder (`written_over_locals`,
  `quote_over_locals`). A `match` that waited where it was made and computes where it is
  written is written as what it computes to. A message's term
  (`quote_settled`) writes each neutral that computes to a variable or a
  number of the `Natural` as that, a number by its layers with what it
  is more than kept as met (`natural_as_met`), and a field of a value
  written with a constructor or a tuple at its weak head as the value of
  that field: what a message says of a
  value is a function of the value, not of the cells an earlier opening
  left, so it is the same whether the machine computed in binary. A
  message is no answer: its term is written within steps of its own,
  which the check gets back, each neutral it settles within its own too,
  and what the rules compute in binary is computed so whatever the
  tuning (`Check::steps_aside`).
- `writer/applied.rs` is the rule of a call run over values, the one way
  a proposer applies a member, a function value or a function a record
  holds to values (`Check::applied`, `Callee`), builds a tuple at its
  tuple type (`tuple_at`) and gives a binder a value (`give_fitted`):
  each value's type is read off it (`type_of_value`) and asked to belong
  to its binder's type as a part a rule takes (`has_type_or_waits`),
  what it leaves blocked answered beside (`Fitted`), and a value
  whose type is not on its head, a function, is checked against the
  binder as the rules check it; so is such a function applied, against
  the type it is given at (`Callee::Typed`), as the family of a shell
  is. A value of another type is
  `Wrong::Unfitted`, the run told both types. `as_type` is a value asked
  to be a type, an `Expected`: `hole_of` and a decider's goal take one.
  The rules' own rules build values with `State::applied`, the raw
  application, since their parts are typed by the rule that made them;
  none of the raw builders is public. The type of a call is read in one
  place (`Check::call_result`): `outer` is typed by its rule there for
  the rule of a call and for `type_of_waiting` alike.
- `writer/proof.rs` writes a proof a proposer found as the solution of a
  hole: steps over values and the steps before them (`ProofPart`), each a
  statement of one sequence, under the binders of a goal of function
  type, read where the hole stands before it is solved, and a proof by
  cases, the `match` on a variable whose branches are each such steps
  (`ProofPart::Cases`), each written under the refinement it was searched
  under, asked of the probe again, and binding the hypotheses the probe
  gives (`case_binders`). A `decided` term is a part too
  (`ProofPart::Decided`, written closed by `closed_decided`), and a
  `cast` (`ProofPart::Cast`), and a sequence of steps of its own, the
  body of a function a proof writes whose steps read its binders
  (`ProofPart::Sequence`): it is the one writer of the proof of a
  hole. A binder a part writes carries its mark (`PartBinder`). A proof
  by cases on a value that is no variable, searched as cases on a
  variable that stands for it, is written as the `match` on the value
  itself, its motive the function type of the hypotheses read over the
  variable, applied to them (`TakenOver`): a `match` on a value that
  waits is stuck, so its value is written back as it was checked, where
  the function of the variable called on the value would reduce and hold
  the hypotheses at their own types. Each branch binds the equation of
  the value and its constructor where the probe of the value says the
  rule binds it, and is `.Reflexivity` there where the rule solves it.
  `over_variable` reads a type with a value in it
  taken over by a variable, for a proof by cases on a value that is no
  variable, and `occurs_in` whether the value occurs in the type as the
  motive of a `match` abstracts it (`quote_abstracting`, which says
  whether it wrote the binder). Decided equality writes its explanation so (`luminus_checker`, `equality.rs`); the
  rules type it as any term and trusts nothing of it. `head_type` is
  the type of the member at the head of a value as its mention reads it,
  and `quote_within` writes a value in the scope of the hole where the
  builder already stands there under binders of its own.
- A call is shown every argument (`call.rs`). Its rule asks the driver
  each binder as a `Parameter`, with its default as a value under the
  arguments before it, so a driver that reads a source which leaves a
  binder out has what to write; the rules' reads none of it. A driver
  may give a binder last (`Asking::answer_last`): the rule gives the
  binders after it a variable that stands for it, which it answers to
  the driver, walks the others, answers that they are walked
  (`CallStep::OthersWalked`), where the driver writes what must stand
  before them, then asks each binder given last again, in a position of
  its binder, at its type under what is given then, in a telescope of
  its own, and asks each binder given in its turn at its type again.
  `Check::given_last` says which a driver gives last: the tokens
  of one value left out, or of a type that may be one once the call
  fixes it, and those whose type the driver searches for (a fact of the
  checker, which it answers as a step, `GivenLast`), the binders
  left out their types read but a proposition, which a type reads for
  nothing but that its proof is one, and
  those left out whose types read them, but none the call computes (a
  key of a call that is compiled, `computed_binder`), which has no
  variable to stand for it, and none a binder given in its turn reads.
  So what a later argument bound
  in front of the statement stands before them, as the finished term
  has it. A comparison of a step that meets an unknown
  is answered to the driver (`CallStep::Waits`), which keeps it to ask
  again where it cannot solve it.
- A function type holds its kind, and the rules read it as stated: the
  kind belongs to the function type where it is written, whatever its
  result becomes at an instance (a field `identity: function (at:
  Object) -> Arrow(at, at)` holds a code address whatever `Arrow` is in
  a value). A function with no `->` is written with the known `Unit`
  for result and the kind that runs (`known.rs`, `is_the_unit`). In a
  block that is being written the kind may not be found yet, and the
  term then holds an unknown for it (`luminus_terms`, `Kinded`). There
  is one read, `State::kind`, behind `kind_read` for a rule that
  branches on the kind, which waits where the kind does, and
  `kind_of_class` for the class of the type. The rule of a function
  does not wait: it walks the body as one that runs and logs the kind
  as it stands, and the replay reads it, since the result the kind
  waits on may be what the body gives. A term written back may hold a
  kind not found yet, and the driver of a finished term reads it through
  `kind_value`, which waits on it. Two function types are compared
  part by part and their kinds after.
- `walk.rs` is the walk of a type: one decomposition of a type at its
  weak head into its parts, each at the polarity it stands at (a field
  `Contained`, a binder of a function type `Negative` and its result
  `Positive`, an argument of a declared former what its declaration
  states), and one driver that reads a property through them, with one
  memo (`Region::walked`), one stack of what every walk is reading
  (`Check::walking`), one rule for a `type` met again and provisional
  answers that are not kept. A property (`Property`) says which parts
  it enters, its answer at a leaf, and how parts join: the class
  (`ClassOf`), whether a type holds a code address (`HoldsCode`), the
  mark of a cell (`HoldsFrame`) or a function type with what is chosen
  at compile time (`HoldsChosen`, which a binder in the program and the
  result of a function type that runs may not hold, an obligation of the
  count), whether a value of it can be built
  (`CanBeBuilt`, `built.rs`), and the judgments with the reach of a mask
  (`judgment.rs`), `OneValue` among them. A `type` is read constructor by constructor, those
  the property reads (`constructors_read`: what a value holds in memory
  is read at the constructors that can be built): the fields of each
  joined, and the constructors joined by `either`, which
  is the join itself for a property that does not tell them apart. A
  `match` that waits joins its branches by `across`, as at an instance
  that will pick one, but where its scrutinee is made of a field the walk
  bound (`each_field`): whoever builds the value chooses it, so the
  branches are joined by `either`, and one that is the same `match` again
  is a further value, which the walk assumes. A new question about every part of a type is a new
  property, not a new walk. Two readings use the parts and not the
  driver: positivity reads a type as written, opening one definition at
  a time, so that it can tell a definition met inside its own opening
  (`positive.rs`), where the walk reads at the weak head; and the layout
  builds a value of `Layout` and is stuck at a type that holds itself.
  `needs_tag` (`matching.rs`) is no walk of the parts of a type: it
  unifies the constructors of one former in pairs, and keeps its answer
  by the former for the whole check.
- `class.rs` finds the class of a type, on its value and so after
  substitution: two answers, in the program and used once, each yes, no
  or not known. It says how a binder holds its value under its mark, the
  kind of a function type that states none, and whether a function type
  takes or gives a value used once. A `type` that mentions itself at
  other arguments adds nothing where the arguments that differ are
  types of one known class (`walk.rs`). A class found from a `type` of the block in
  work that lacks constructors (`Check::forming`) is not final: it is
  not kept, what a rule owes of it is asked when the block ends
  (`ends.rs`, `block_ends`), and a kind that reads it stands at the least one
  until the type has its last constructor, when all such kinds are
  found together, in place (`kind_of`, `kinds_owed`). A rule that
  branches on such a kind waits on it meanwhile (`kind_read`).
  A rule that reads only whether a type is in the program and whether it
  is used once asks `Check::counted_class`: the whole class of a function
  type costs its nesting. Inside a value held `tracked` a `ghost type` is
  read by its fields (`class_under_tracked`): a field or a binder marked
  so, a field a `match` takes out of such a value (`held_local`), and a
  part a value is built of where the value is held so. How a part is
  held where it is given is one decision, the methods of `Given`
  (`count.rs`), which the walk that logs (`enter_held`) and the replay
  (`held_position`) both ask; `Given` is asked, never matched. A tracked function
  holds every part but an argument of a callee that runs so, and an
  argument of a tracked callee is held so from any caller
  (`Given::tracked_binder`). The function of a call whose type is held
  `ghost` stands where a value nothing keeps does (`SubjectKind::Callee`):
  a `match` whose value is a `ghost function` runs where a branch runs
  (rule 5).
  Two binders are one where their marks hold the value alike at every
  instance and the type can have both (`Check::marks_one`): conversion,
  the telescopes, a function against its type and the row of `Equal`
  ask it. A mark written inside a type is owed of its class
  (`Check::mark_inside`, `TypeClass::changed_by`) and leaves no trace in
  the term.
- `count.rs` is the log of the count of uses. A rule of typing says
  where each part stands before it asks its driver for the part, and logs
  what it binds, what is used and each call. It says the kind of the code
  where the walk stands (`Check::kind_here`: erased, tracked in a
  tracked function, or code that runs), which a driver gives a join
  point. One engine replays it, each
  event once (`replay.rs`, `Engine`): a checker over each statement
  of a sequence of the definition's own once it is finished, where no
  attempt is open and every unknown so far is solved
  (`Check::count_finished`), reading inside the parts still walked
  around it, which it places early (`Count::place_early`), up to a
  subject no rule took yet, whose rule says where what follows it
  stands (`take_subject`), and
  `Check::settle` over what is left once the member is whole; the rules
  over the member, at its end. It answers what it refuses. Both runs
  write the same log and replay it by the same code, so the rules take
  no count on trust. A part a later rule places is walked from
  `Check::part_apart_begins`, and nothing inside it is read before it is
  taken. A driver that
  walks a part later than where it stands marks the place
  (`Check::later`) and walks it between `Check::resume_begins` and
  `resume_ends`: its events are
  replayed where the part stands. The rules keep nothing of a search:
  whoever searches what a path has left reads the log through a view
  that writes nothing (`writer/logged.rs`), and each event has a stamp
  given once, never taken back, so a reader finds by itself how much of
  what it read a checkpoint left (`log_kept_through`).
- `replay.rs` is the replay of that log: one engine that walks the
  paths once (positions, statements in front, the scope with how each
  binder is held, functions, `match`es, where control never gets, the
  outermost constant standing) and calls each analysis at fixed hooks
  (`Analysis`), each with its own state and its own join. `uses.rs` is
  the count: a use fills the slot of its local in O(1), and the branches
  of a `match` are joined on a trail of the slots they filled.
  `closed.rs` is what the checker computes and whether the path is
  decided, `runs.rs` what runs and where nothing does, and `region.rs`
  the atomic region: while an `Opened` (`Known::Opened`) of an
  invariant that is not `.Local` is held, a call that runs is one
  instruction (`Known::Instruction`), LUS4024 and LUS4029. What a lambda
  captures is kept beside the log, erased or not, since a fact is
  mentioned where nothing is logged: the count keeps the lambdas open
  (`Lambda`, pushed by `function_begins` for a function that is no join
  point) and the type positions (`enter_type`, where a mention is no
  capture), the rule of a variable notes a local made before the
  innermost lambda began (`Check::captured`), and `settle` judges each by
  `Capturable` with the facts of its environment (`replay/captured.rs`,
  LUS4028), but where an erased lambda's result is objective.
- `looks.rs` is a look (`language/tokens.md`, A look): a call of a
  tracked function that gives back each token it takes at its type, and
  nothing else counted, is a term where nothing runs (`Check::looks`,
  read at the call's arguments, which the rule of a call asks once they
  are given, and `callee_verdict`), and the load of a tag is one where
  code runs (`tags.rs`). Either logs one `Event::Look` with its tokens as
  given, wherever it stands; the replay reads it even in a part where
  nothing runs (`owed_only`), resolves each token to a place
  (`looked_place`) and the count asks that each is held in the program,
  each once, and that none was used before the point the look needs
  them together: where it runs, or the last of their bindings
  (`replay/uses.rs`, `looked`, by a clock of bindings and uses).
  `Check::looked_in_hand` is the question a proposer asks before it
  writes one.
- `action.rs` is rule 6 of Rules. A block states on each definition
  whether it is an action, with a rank; the rule of a mention and the rule
  of a call log the reasons a body gives, the replay of the count keeps
  those that stand where code runs, and `stated_action` checks what is
  stated against them. `Check::call` has a verdict for the call: a term,
  or a new value. A definition that is an action does not unfold, and a
  part a rule looks at or gives to a binder holds no call that is no term,
  so what such a call gives is the name of a statement. Where the block in
  work has not decided a member (`Read::acts`, which a builder answers
  none until `set_acts`), a rule reads it as no
  action and says where it leaned on that: the verdict `Undecided`, the
  binding marked provisional, and `Check::lean`, a list on the check
  taken back with a checkpoint. A run that writes the
  block sets the value of such a binding aside until the block ends
  (`Check::decide_late`, `settle_late`): its value is an unknown, so no
  rule opens it meanwhile. What a verdict leans on is a `Leaned`: such a
  member, or a statement reserved in front whose part is not walked yet,
  on which a function whose body holds the statement leans too
  (`Ran::Leans`); the block in work answers a member once it states it,
  and the check a statement once its part gave its verdict, which the
  check keeps beside the value of the statement's entry
  (`settle_reserved`, `Check::leaned_decided`).
- `constant.rs` is what the checker computes (`language/values.md`,
  Constants and keys). A binder and a statement of a sequence hold
  whether their type is written `constant T`. The argument of a key at
  a call that is compiled (`compiled_here`: its callee is no erased or
  tracked function, and no erased position, tracked function or function
  the checker runs stands around it), the value of a
  constant of a sequence and the value of a definition of class `free`
  at the top level stand in a constant standing of the count's log
  (`Standing::Constant`, `Event::EnterConstant`, `At::Checked`): nothing
  is counted there, and a use of a local bound outside it that is a
  variable of the program is `NotClosed`, read off the closed bit each
  binder of the replay carries (`closed.rs`, derived from `Origin` and
  `Holding` with no rest, a binding closed where its value is: from the
  first event of its value's walk, which a statement bound in front of
  the one in work takes from where its part `Began`). At the
  end of the outermost standing the value is read to a normal form that
  must be a value form or stuck only at a constant of the definition in
  work (`Origin::Constant`), `Stuck` otherwise (`stuck_at`); a vector
  literal, `splat` or `insert` projected to its vector
  (`Known::VectorLiteral`), is a value form where its arguments in the
  program are. A path the
  checker cannot decide is one place: a `match` on the spine of a value
  whose subject stops, at a variable or at a call that does not reduce,
  is `StuckAt::Path`. So a constant that stops there, read where it is
  computed or used where it is not closed, and a constant binder of a
  join point, are `UndecidedPath` (LUS2034): a constant written on a path
  the checker does not decide, judged where the paths meet, since the
  checker hands a written constant out of its part whether read or
  not. A constant is closed by its type and judged once, where it is
  bound: a standing that reads one whose value was refused is not asked
  what it computes to. A call of a function the checker runs stands on
  any path. A piece a
  pattern takes out of a constant is a constant (`is_constant`). A body of
  a function inside a standing is code that runs again. A binder whose
  type is a sort or a family of types of a function that runs is a key
  without the word (`chosen_at_compile_time`). A key is called through,
  so a call through it is a term, and a `match` on a constant is
  decided in each copy. `Wrong::KeyOutOfPlace` is a key, or a binder
  chosen at compile time, on a function that runs and is not the whole
  value of a definition (`at_value_of_definition`), a key on a field, or
  one whose type names a binder before it that runs. The checker asks
  the same rule of the one reading of a signature
  (`type_chooses_at_compile_time`) to decide that a local function is a
  member of its own. The rule of a function takes the signature as a
  part (`function_of`), so its walk stands where the function does,
  wherever the checker read it.
- A function the checker runs (`Kind::Checked`, a result `constant U`)
  gives a value the checker computes at each call (`callee_verdict`):
  each argument in the program stands where a constant does, unless the
  call is itself in such a body, where nothing is compiled
  (`count.checked`); each binder is a constant, and what its body runs
  makes no definition an action. Evaluation does not open a call of
  one: a rule that compares runs it with the checker's memory to a
  value form (`constant.rs`, `checked_call`). That memory keeps no
  store: what a cell holds is the content in the type of its access,
  which each read and write takes as an argument, so a read names its
  value through `.Initialized` (`equation.rs`, `named_by_constructor`);
  an allocator (`Known::Allocates`) never fails while the checker runs
  (`State::checker`) and gives new variables of origin `Allocated`,
  which no value form holds (LUS2035, `StuckAt::Allocated`). Two
  allocations are two variables, never one value, and nothing orders
  them, so no counter has to agree between the checker and the
  rules. A store of cells would be a second account of what a cell
  holds beside the type of its access, which the rules would have to
  run again or trust.
- `equation.rs` is a declared function computed by the equation of its
  result: where the result is an integer of a fixed type and an
  equation of its number, or of that number modulo the size of the
  range as `pattern` reads a signed value, at a closed number, the call
  is that integer and a new variable for the proof. A first field of
  another type is named by a later field that equates it to a value or
  puts one constructor around both; a field between is that field of the
  call, left whole, and such a call computes only under a projection of
  another field. A result of two
  constructors of one field each, a `Decision` or a checked form's
  `Result`, is the first side whose field computes: a record so named,
  or a proposition proved on closed numbers alone, with a new variable
  for its proof. It is read by the shape of the type alone, of a call
  used whole (a rigid value) as of one under a projection or a `match`,
  and a call at its keys and then at the rest is one call. A vector is
  known by its lanes (`Known::Lane`): `lane(v, i)` of a field of a call
  of a declared function is what a later field of that call's result
  states of the lane, each of its conditions proved on closed values,
  and only where every field that states it agrees (`lane_value`). A step that opens a neutral by comparing, a cast, a `match` on
  a proof and this, is in one list, `compared_step` (`spine.rs`), which
  `Check::weak_head` and conversion both ask. It walks the spine of the
  neutral once, and each step takes the `Spine` and no neutral: it says
  which node it gives the value of, and the one walk keeps it in that
  node's cell where the step says so and eliminates the nodes above
  again. A step that walks a spine of its own fails the structure test
  (`luminus_cli/tests/structure.rs`, `= of`).
- `join.rs` is the join point: a function bound by a statement of a
  sequence, typed in the scope around it under its own name, whose
  name is never a value. Its statement states its list over its own
  binders, or that it is `unbounded`; a call of it inside its function
  is read against its binders where it stands (`termination.rs`, a body
  in work is a member or a join point). While its sequence is typed its
  name is a variable whose calls run what its function runs
  (`Origin::Join`); an evaluated sequence gives it the head
  `Head::Join`, the sequence and the cursor of its statement, which
  opens behind the guard of a list and compares as one statement of
  one term. Its function reads what is around it but a value used once
  (`JoinCaptured`), and its name stands only as a callee
  (`JoinNotCalled`). A label is a join point whose body is the rest of
  its sequence: its statement binds its name and then its parameters,
  its value is the entry, which runs where it stands and is the value of
  the sequence from there, and a call of it opens the sequence from the
  next statement with the parameters given (`label_called`). The rest is
  its body for the count and for termination to the end of the
  sequence (`Opened::Label`), and what a parameter is of the binders of a
  body is the least of what the calls of the entry gave it; so is a
  binder of a join point its function never calls, of what the calls
  after it give it, which an argument read inside it as no piece waits
  for until the mentions are taken. Before a `match` is written its
  driver may ask which constructors fit under the refinement of a path,
  and what the branch of each binds (`Check::probe`), which logs and
  writes nothing.
- `holds.rs` is what may not end, followed through a record: a
  definition states with its list where its value, or its function's
  result, holds what may not end (`Termination::holds`), a grammar of
  field paths read by `State::below`. A mention of a definition that
  holds some gives a part that carries it (`Typed::holding`); a call,
  a field, a constructor, a tuple, the branches of a `match`, the other
  branches of a statement that takes a value apart, to the end of its
  sequence (`take_ends`), and the end of a sequence pass it on, a binding passes on what is under a field
  and takes what the value is whole as a mention, and whoever takes the part
  says where it stood: the value of the definition logs the places, an
  argument of a former stands, and anywhere else it is a mention, which
  an `unbounded` join point is too: the definition may not end there,
  and where code has to end it is LUS5003 (`MayNotEndErased`).
  Admission checks each place logged is covered by one stated
  (`stated_holds`, `MayNotEnd`). A definition whose whole value holds
  what may not end never unfolds. A run that writes a block asks what a
  member of the cycle in work holds when the cycle closes
  (`HoldsQuestion`).
- A driver that binds a statement in front of the statement in work
  marks where that statement began (`Check::statement_depth`), with the
  erased positions around it, so that a part where nothing runs is bound
  in front only of a statement where nothing runs and from no type of it
  (`Check::erased_in_front_of`), and writes the one in front between `Check::front_opens` and the
  close of the mark it gives (`front_closes`): the replay stands its
  events where the statement began, as the rules walk it among the
  statements of its sequence (`Event::Front`). The mark is a bracket of
  the count's, as every other (`Bracket`).
  A statement reserved in front (`Check::reserve`, `writer/writes.rs`)
  binds its name before its part is walked: its value is an unknown of
  the scope where it stands, and the name's value is a second unknown,
  which `settle_reserved` solves to the part, or to the name itself
  where the part gives a new value. Nothing can have opened the value
  of an unknown that has none, so deciding late changes no answer.
- `termination.rs` is termination. A block states for each definition a
  list of parameters and ranks and the position its cycle of calls was
  whole at. The rule of a mention logs a mention, in a declared type or
  a body, of a definition of the block whose cycle is not whole
  where the rules stand (`Check::stand_at`); the binders of a declared type that is a function type
  as written are the parameters there: the rule of that function type
  is given the `AwaitedSignature` that `signature_first` makes, read
  from the source or from a type written back (`written_signature`,
  `written_over_locals`). A
  value the writer writes back as a part where nothing is counted, and
  a type it writes back, are read there by the driver of a finished term
  (`Check::written_back`, `written_typed`) where they mention a member
  of the block, and so is the solution of an unknown (`solve_to`), so
  their mentions are logged as the rules log them. The function that
  is the body of a member or of a join point is the one whose rule is
  given the `AwaitedBody` the step that begins that body makes
  (`function_caller_begins`, `DeclaringJoin::answer`; `Check::function`,
  `function_of`). Each is a value moved into one rule, so a function or
  a function type read back, or written inside a type, is neither;
  the rule of a call adds what each argument is of the parameters of the
  definition in work, read off its value where the call stands, or,
  for an argument still an unknown, when the mentions are taken;
  `stated_termination` compares
  each with the lists. A driver says which body it walks
  (`caller_begins` or `function_caller_begins`, `caller_ends`). A definition of the block in work
  unfolds only where its cycle is whole, and a call of one whose list
  names a parameter does not unfold where the argument there is a
  projection or an application of a variable (`evaluate.rs`). The
  answers that read the position are forgotten where it moves
  (`position_moved`), and no cell keeps what read it.
  A rule that makes a call go down in a new way is a new `Measure`
  (`luminus_terms`), compared in `goes_down`, and a new answer of
  `Check::passed` for what an argument is.
- `level.rs` is universe levels. A level is a sort of a block read under
  an instance, and one path is one level and one instance. A sort holds
  the level a rule found for it: one level, one above, or a `max`. A rule
  that needs `lower + steps <= upper` asks the check (`Check::fact`), and
  two mentions of one member whose arguments are one are one mention
  where the check says so (`instances_one`): kept and asked of the ranks
  where the check keeps facts, yes where it keeps none. `check_table` checks the ranks a block states against its
  facts, with no graph and no search: a rank for each level raised that
  satisfies every edge, which shows the edges go up a level around no
  cycle, and for a path raised each edge that leaves it in the block it
  reads. A rank and its steps are compared exactly (`at_most`), and every
  sum of steps goes through `up`, which says `Bound` where it does not
  fit: nothing a proposer writes saturates or wraps into a yes. A path not raised has the rank the block it reads gave it. The
  place of each site, which gives its variance, is found by one walk of
  the terms.
  A sort written `lowest` is at the lowest level and has no site; what
  holds a type stands above it, so one given there closes a cycle, and
  "holds no type at any depth" is this rule and no walk.
  The binders of a constructor that are the parameters of its former
  are of their types at the same levels, so a field that reads one
  puts the `type` at least at its level.
  A new form that is a type says the level it stands at in the sort it
  gives: one level, some steps up, or the `max` of its parts
  (`Region::highest`, `raised`). The type of a sort a walk writes is the
  sort one level up (`Check::type_of_sort`), so a type written back from
  it has its own site; `Value::sort` is for a place where no term gives a
  level, as the type of an unknown. A comparison that is tried and may be
  given up marks the facts kept (`Keeping::mark`) and gives them back
  with the pairs found equal since, and a checkpoint of the check does
  the same with the rest of what it takes back.
- A value of a mention, a rigid or the head of a definition, holds a
  `Mention`: the member and the reading of its block, the instance its
  type and its body are read at (`value.rs`). The block is said once, by
  the reading. A mention is made from a term (`State::mention_of`), by a
  rule at no site (`by_rule`, `unsited`), or from a mention of the same
  block and a member its declarations name (`constructor_mentions`,
  `former_mention`), so no member is held beside the reading of another
  block. Quote writes the site of a mention from its reading alone
  (`written_site`). A `Global` pairs a member with its block only where
  a target is resolved or a declaration of the block names it
  (`luminus_cli/tests/structure.rs`).
- `facts.rs` is what a check that keeps facts does with one: it keeps
  it, by the paths of its ends, and what it kept is what the block states
  once it is admitted (`ends.rs`, `Check::admit`), by the sites the
  frozen block keeps. A check that writes a block (`Check::new`) keeps
  each, with who finds the ranks (`Keeping`), and the admission takes
  them when the check ends, so only that check states the levels of a
  block; one that asks of blocks that stood (`Check::asking`, for
  `rule_stands.rs`) keeps none and answers yes. A `type` that nothing
  binds is set apart in a block of its own when it has its last
  constructor (`Check::shape_apart`): that block states what the facts
  kept so far say of its sites (`levels_set_apart`, which leaves the
  facts as they are), and its sort is closed in the check from then on
  (`close_sorts`):
  what is at most the sort is read against the parts the block states
  it is the `max` of, and is never one more part. The facts are derived; the ranks are evidence, found by who the
  proposer hands in (`Ranks`), which is asked as each fact comes whether
  it can stand, since a rule needs the answer where it asks. An answer
  steers the walk and is trusted for nothing: the ranks given at the
  end are checked against every fact kept. `Ranks` is handed the facts
  by a shared reference, each level by its path, and writes none: it
  reads the edges that leave a path (`Facts::kept`, `linked`, `read`)
  and names the levels its search reaches in its own state, so a block
  states the same levels whoever proposed it. Two mentions made one are
  a link, kept once and read where a level under one is read
  (`Facts::linked`, `level.rs`, `leaving`), never kept a level at a time.
- `ranks.rs` is the `Ranks` a proposer uses, `LeastRanks`: the least
  rank of each level, raised as the facts come along every edge and link
  that leaves a level raised, with the fact that closes a cycle answered
  no; two mentions made one ask the link of each level under them whose
  rank may differ from its twin's. The admission checks the ranks it
  found and never makes one.
- Fit is a direction of conversion (`convert_fit`): a sort at a level at
  most the other's, a function type by its result, a `type` by its
  covariant levels. `fit_or_waits` and `has_type_or_waits` ask it;
  conversion makes two sorts one level.
- The rule of a statement that binds a name is `bind_type`, the walk of
  the value, then `Binding::answer` and `Valued::bound`, so that a driver
  may bind other names of the sequence in front of it while it walks the
  value (`bind_in_front`).
  A type a driver reads for its value alone, as `decide(P)` reads `P`, is
  walked in an erased position by `read_type`, and its term stands
  nowhere in the block.
- A driver tells a rule three things beyond the types of the parts:
  where the part is in the source (`Check::at`), that a part it walks
  before the rule is a subject (`Check::subject`), and that declarations
  are not whole yet (`Check::declaring`), since a `type` has its class
  with its last constructor.
- A sequence is one frame of the environment, filled statement by
  statement in a loop, by evaluation and by its rule alike. Its rule gives
  each name a binding: a local that has a value, equal to itself in O(1)
  and opened where a rule needs the value, as a definition is.
- A record, a tuple type or a `type` of one constructor and no index, is
  taken apart by its fields alone: `eliminate` refuses it, and conversion
  has eta for it (`convert.rs`). A field of any value is read through its
  constructor (`record_by_constructor`): the record's, else the one the
  value is at its weak head, as a branch that refined it knows, else the
  one its type leaves by its indices (`alone`). A projection and the frame
  of a cell read it; only a record has eta. In the count a path through a
  local a branch refined is a path through the field it bound there
  (`through_refined`), and the driver says where each field of a branch
  stands (`field_stands_at`), as the rule binds them before it offers the
  branch.
- A `type` states how many of its binders are parameters; the rest are
  indices, which the result of each constructor fixes. What it states is
  what it is: a parameter left unstated is an index its constructors
  give, a type the source can write too (`A(k: Natural): Self(k)`), so
  that the longest run is stated is the checker's reading of the
  source and nothing the terms can show. `matching.rs` is
  the rule of a `match`: it refines. For each constructor the indices of
  the type of the scrutinee are unified with those the constructor fixes,
  then the scrutinee with the constructor over its fields (`unify.rs`:
  deletion, solution, cycle, injectivity, conflict, tried in one order
  over one list, with no search). A constructor that does not fit needs
  no branch; the branch of one that fits is checked with the variables
  the unification defined in force. Each branch is checked at the motive
  at its constructor, one that does not fit too, but at the scrutinee
  where the constructor is of another type. A `match` holds its branches by the
  number of their constructor, with a default branch for the
  constructors that have none. The default branch does not take the
  value apart: the use the `match` made of a scrutinee used once is the
  branch's to make (`count.rs`, `GivenBack`). Where rule 5 asks how
  many constructors fit, of a `match` that runs on a value out of the
  program or of a `type` with no tag, the replay asks each whether it
  fits and can be built (`fitting`, `built.rs`): LUS4003 where two do. A branch binds its fields, then one
  erased variable for each equation its unification left, of the type
  the term states for it, which the rule checks to be the known `Equal`
  of that equation (`bound_equations`, which the probe gives whoever
  writes a branch); a branch for a constructor that does not fit binds
  the equations it began with, or none where it states none, so a term
  typed where its scrutinee is a variable stays typed under a refinement
  of the variable. The default branch binds one erased
  variable for each constructor with a branch of its own, of the type
  the term states, which the rule checks to be `function (fields,
  Equal(scrutinee, .C(fields))) -> Empty`, and of a `type` with an index
  `function (fields, Equal((indices, scrutinee), (its indices,
  .C(fields)))) -> Empty` at the tuple type of the indices and of the
  type at them (`states_exclusion`). Evaluation gives a hypothesis a new variable of
  the stated type where a `match` takes its branch.
- A `match` on a class of a quotient whose type is no proposition holds
  the proof that its branch gives one value for related values, under
  two values and the proof that they are related: the rule asks its
  driver the proof, and the branch at each value where it wrote none
  (`matching.rs`, `Respecting`), and no value reads it.
- A variable a branch learns the value of is a binding for the extent of
  the branch (`value.rs`, Refinements): nothing is substituted in the
  context. The refinements are a tree, of which those in force are one
  path; ending one forgets what read it, and a class found before one
  is not read under it (`answers.rs`). The count's log holds each, and its
  replay defines the variable again where the branch stands. A driver
  that leaves work for later keeps `Check::refinement` and stands under
  it again with `refine_to`.
- `open_statement` of a variable with no value gives names that are
  variables, each a piece of it (`Origin::Field`), and defines the
  variable as the constructor of them, or their tuple, to the end of
  the sequence (`Opened::Refined`): a path of it then reads what a
  branch learns of its names.
- `take_statement` is a `match` whose branch for one constructor is the
  rest of its sequence: the fields are names of the sequence and what
  was learned holds to its end (`take_ends`), so a block of such
  statements is one frame. It states the type of its sequence, as a
  `match` its motive, which the rule checks the type expected fits. A sequence that holds one is checked against
  a type and never has its type found.
- `known.rs` is the names the rules know. A block states which of its
  members are `Unit`, `Empty`, `Equal`, `Equivalent`, `Quotient`,
  the formers of the judgments (`Judged`: `Objective`, `Splits`,
  `Capturable` and `NoMask` declared, `NoSize` and `Plain` defined, whose
  definition the judgment is trusted to prove) and `Computes`, the
  instance of a judgment at a former (`Instance`), whose type is the
  binders of the former in order, each of the former's type and given to
  it as itself, then premises, each a judgment at a type or a
  proposition, a fact the proof holds (`is_instance`, `Premise`); the
  instance of `Splits` is the former's instance of `Fractional`
  (`Fractional`, a `type` of one family of tokens over a part), whose
  binders are the former's but its part, the first of the known `Part`
  (`part_binder`), and which gives `Fractional` of the former abstracted
  at its part, so `instance_premises` gives it the arguments but the
  part and the cut below part 1 scales a token whose former has one
  (`cells.rs`, `part_position`); a
  declared former the backend's
  table lays out or the rules of a cell read (`Former`),
  `layout` (`Layout`), `rep` (`Rep`) and the words of the library it
  gives (`RepWord`), a static address (`StaticAddress`, whose call at
  value forms is one), a range of an array and an address at another
  type (`AtOffset`, `Retype`, each checked of the count of binders the
  step of an address reads by place), `Divisible`, whose instance a cut
  by field takes in the place of the shell (`divided.rs`), `Shelled`,
  whose instance a cut with a shell takes for a token of another former,
  `pack` and
  `unpack` (`Packing`), through which
  the frame of a cell of `Unaligned` of a record reads its fields
  (`cells.rs`), `outer` (`Outer`), whose
  call the rule of a call types as the address of the record whose
  field it is given and which converts to that address (`typing.rs`,
  `outer_result`; `equation.rs`), `from_bits` (`FromBits`), the types of numbers
  `Natural`, `Integer`,
  `List`, `Sign`, `Width` and `FixedInteger`, `replicate`
  (`Replicate`), checked by its two equations, an operation of a number
  system (`Operation`) and a view into one (`View`), each with the
  members its rule produces, and
  `stated_known` checks the shape the rule reads: nothing is taken on
  trust, and no table of the run holds them. An operation is one role
  whatever its system, and its check follows how the system is built
  (`stated_operation`): the equations of an operation the `Natural`
  computes in binary (`stated_computed`), the reading at each run of
  constructors for any other of the `Natural` or the `Integer`
  (`reading.rs`, `stated_by_reading`), and the body for one of a
  fraction type (`stated_fraction_function`, `stated_fraction_order`).
  A member of a role that a
  rule asks for by the member the role names (`Known::stating`) is one
  the block in work states it read beside its terms (`Block::rules`),
  and so is the lemma of a rule of computation: one key, the kind of
  the role (`Stating`) and the member it names. The member of any role
  but a rule's, whose lemma names itself, is the one its row answers in
  the data the driver gives (`stated.rs`, `RowsInForce`), whatever the
  block states: the checker's check and the admission are given the
  rows of the scope of the block alike. For the block in work the check
  writes the mention, once a member, at a site of its own, and the
  admission refuses a block that states another member than a row its
  check asked answers (`NotStatedAsRead`, `Check::take_rows_asked`). The
  mention is checked to be stated so (`Check::stated_mention`).
  A rule that writes a member of the library into a term adds a
  variant of `Stating`, and no map and no hook.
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
  Each operand has a second slot, what it is more than as the call or
  a constructor held it (`Operands`), and an answer that is the call
  again, an order or a difference with their shared closed part
  dropped, is built on that slot, never on the value opening gave
  (`operate`): the definition calls itself on the fields its `match`
  binds and then waits on them, so the two wait on one value, and a
  rule on a call there is read whether the machine computed in binary
  or not.
  `stated_computed` (`known.rs`) checks the equations that define the
  function with `State::computing` off, so no equation is answered by
  the step it justifies; the top of the module says what is trusted and
  why the equations fix the function.
  A new literal is a variant of `LiteralNode`, with its fields shown to
  the collection (`each`) and its reading as a constructor in
  `constructor_parts`. A new operation computed in binary is a variant
  of `Operation` (`luminus_terms`), its operands in `computed_operands`,
  its equations in `stated_computed` (`known.rs`), its step in
  `operate`, and its role in `state_role` (`luminus_checker`,
  `definition.rs`).
- `arithmetic.rs` is the layers of a number: a value read through
  every `.Successor` and closed number it is more than, two such with
  their lesser closed part dropped, and the constructor of an `Integer`
  a value is written with.
- `reading.rs` is the one reader of numbers. Conversion asks it of two
  values of which one has an arithmetic head, before they are compared
  by their parts (`linear_one`, `Extent::Linear`): the two are one
  where they are one linear form, a constant plus atoms with
  coefficients, whatever the number system, a product read only by a
  closed factor; it only accepts a pair. Decided arithmetic reads a
  hole by the same text into a problem (`luminus_terms`,
  `arithmetic.rs`, `Extent::Whole`): one text that the
  checker runs to search and the rules run to check, so both read
  one problem with its unknowns numbered alike. A value met again is
  read once, and a term in one environment is one value
  (`Region::suspended`), so a shared term costs its one reading.
  `Check::is_number_operation` says whether a value is a call of an
  operation it reads by its role, which decided equality takes as one
  number and does not open, and `Check::read_as_more_than_an_atom`
  whether the reading of a value alone is more than an atom of its own,
  which decided equality shares with the arithmetic. A value that waits is opened a step at a
  time, by evaluation and, where evaluation does not open it, by the
  step a rule that compares takes (`compared_step`), so a closed number
  a declared function computes is read as its value. A proposition is
  read by
  its head as it stands and opened one step where that is none of the
  goal forms; a number into a polynomial over atoms, which are told apart
  by conversion as they stand. A value that meets an unknown of whoever
  runs the rules is not read. A closed number is read as the number it
  computes to, whether or not it was computed before, so what a cell
  holds changes no reading. An operation is read by its rule, whatever
  its body (`Known::Operation`). A fraction type is read at the rational sort,
  by the laws the block states its holes read (`Check::stated_mention`),
  each checked by reading its type (`stated_law`). `depth(P)`
  (`Known::Depth`) is the nested maximum of the bounds `P` reaches
  (`judgment.rs`, `reach`), and an atom where `P` reaches only itself, a
  mask at `.Top` or a bound under a binder of `P`. `nodes(T, v)`
  (`Known::Nodes`) is one plus the `nodes` of each field of `v` where it
  is written with a constructor, `n + 1` for a closed `Natural`, and an
  atom otherwise and at a proposition or a quotient (`counts_nodes`). A reading lists the calls it read as a
  product, a quotient or a remainder (`Reading::calls`), for group 2 of
  the hypotheses the checker makes.
- `judgment.rs` is a judgment read off a type, `Objective`, `Splits`,
  `Capturable`, `NoSize`, `Plain`, `NoMask` and `OneValue`, and the bounds of a mask
  a type reaches, which `depth` is the largest of (`reach`): one walk,
  which a checker runs to search and the rule of a decided term to
  check, as a property of the walk of a type (`walk.rs`). It calls no
  one: the facts are data it is given (`JudgedFacts`), each part asked of
  them before the rules look, a fact over parameters matched as a rule's
  left side is and then checked; a premise of an instance that is no
  judgment is answered by a fact, and where none does it fails in the
  driver of a finished term and is owed in a checker's (`Premises::Owed`), taken
  to hold and handed back in the order read (`FactRead`), which is exact
  since the walk is one conjunction that stops at its first part that
  fails. `judgment_goal` reads a goal a step at a time, so a
  definition stated a judgment is its goal before it unfolds, through
  `Check::goal_head` (`shape.rs`): the one reader of a goal's head, each
  function type on the way given to whoever opens it, each head shown to
  whoever stops there before it is opened a step as conversion opens it.
  The deciders' driver, `decide`, the table of instances and what
  decided arithmetic reads of a proposition read through it too; the
  structure test lists who else may take a step of a goal
  (`luminus_cli/tests/structure.rs`, `DECIDERS`). A `type`
  met again inside its reading holds (coinduction), and so does one met
  at other type arguments that have the property; at a declared former
  the class answers, or the arguments the walk enters, or an instance
  of the judgment the table holds at it (`Judgment::at_declared`;
  `Known::Instance`, read through `Stating::Instance`) whose premises
  hold, each walked at its type (`instance_premises`): so a `tracked`
  former with no instance of `NoMask` is of its thread, and one of class
  `free` or `linear` has no size and is not plain but by an instance. A
  field of a `type` whose type mentions a former of its thread is
  `OfItsThreadStored`, LUS4025 (`stored_of_its_thread`, the walk of
  `NoMask` where a type variable holds). A declared former reaches the
  level of the binder its declaration names (`Declaration::External`,
  `depth`; `depth_binder`). A decided term of a judgment has no
  certificate: its hypotheses are the instances of the facts used, and
  the rules read the type again with their types as the facts; a fact
  is read where it is the first that answers a part the walk asks, and
  only those are asked for (`asked.rs`).
- `certificate.rs` checks a certificate against a problem by adding and
  multiplying integers, and two facts by multiplying their forms out over
  the table of products the problem states and its `Product` steps
  number (`luminus_terms`, `Products`), and refuses a step no end reaches
  through the facts each step reads (`reach`, `Unrefuted::Unread`): what
  the steps name of the problem is its `Read`, and the searcher cuts by
  `reach`. `decided.rs` is the rule of a `decided`
  term, which is closed: its goal, a function type over the locals it
  reads and its hypotheses to what it proves, is typed where no local is
  visible and nothing runs, its binders opened, the types of the
  hypotheses read and refuted with what is proved by the certificate
  (`NotRefuted` otherwise), and every hypothesis must be one whose
  statement it read (`Reading::named`, `Unread`). Its site applies it to
  the locals and the hypotheses, which the rule of a call checks.
  `decided_reads` is that reading, which quote runs too where it writes
  a decided value into a block, so the block states what it reads.
- `asked.rs` is the one record of the parts of evidence a finished term
  holds: the driver hands each to its rule as the rule asks for it by
  its place, and refuses `Unread` where the term holds one never asked
  for. The decided rule asks the hypotheses its evidence read, the
  `match` rule the proof a quotient owes; so a term holds only what its
  evidence reads, and no rule compares counts of its own. As a value a
  decided hole is a proof nothing opens (`Head::Decided`, the closure of
  its term), which quote writes back as its closed goal, applied to what
  it was applied to. The decided term a writer solves a hole to is
  closed over the locals it reads, written as binders of its goal
  (`closed_decided`, `quote_closed`), so an unknown of their scope in
  it waits to be solved first (`Escape::Waits`).
- The row of `Equal` at two integers of a fixed type is the equality of
  their numbers, `natural` unsigned and `integer` signed or of a sign not
  known, the member the block in work states it read
  (`equality.rs`, `row_of_numbers`): `integer` is a view of every fixed
  integer, which the one view per former of the table cannot say. At any
  other declared former with a view it is the equality of the numbers
  through the view (`row_of_view`): the instance of `View` the block in
  work states it read of the former (`Stating::View`), checked at
  admission to be one (`Known::ViewOf`, the binders of the former in
  order), applied to the arguments of the former. A `type` keeps its row
  by its constructors.
- Proofs and tokens (`convert.rs`, `judgment.rs`). Whether a type has
  one value is the walk of the judgment `OneValue` with no fact
  (`Check::one_value_type`): a proposition, a record of fields of one
  value, a function type into one, and a declared former by its instance
  of `OneValue` and its premises. Conversion, the cut and the mend
  (`cells.rs`, `Piece::Token`) and the checker ask it, and nothing
  else reads one value. Two values that are both known to be of such a
  type convert before either is opened: a variable by the walk of its
  type, kept by the type, what a member stated to give a proof gives, and a call or a field of one of those, told by one bit
  of the neutral. A definition that gives a proof never unfolds, and an
  argument at a position declared of a proposition is never forced. The
  type of a value that waits is asked last, where the answer would be
  that two values differ.
- A definition stated to unfold only on closed arguments
  (`Stated::only_when_closed`) is opened by the machine where they are
  closed as they stand (`State::closed_as_they_stand`, nothing
  computed); else by a rule that compares, where they are closed once
  computed (`Check::is_closed`), keeping its weak head, or against a
  value of another head whatever they are, keeping nothing
  (`convert.rs`, `held_step`); and where a value is asked for its
  constructor (`constructor_written`). Against a number it is an atom
  of the linear forms.
- Two `match`es that wait are compared by the value each waits on and by
  what the term reads of its environment (`reads.rs`): a variable read
  only through fields at those fields; two of two terms by their motives
  and branches. Two sequences stopped at a statement that takes one value
  apart are compared the same way: of one term at one statement by what
  it reads, the names bound before among it; of two terms by the
  constructors their statements are for, each sequence taken up at each
  of those over the same new variables.
- `equality.rs` is `Equal`, `cast` and `ap`. An `Equal` stays its former
  as a value and `row` opens it by the head of the type of its sides. A
  row over binders or fields is a telescope that gives the types of the
  row (`RowNode`), so `telescope` and `record` answer for a proof and
  the rules of a call, a function, a tuple and a field read it as any
  value. Conversion opens a row only where two types would differ. The
  equality of two types of one shape, two function types, two tuple
  types or one `type` at two runs of arguments, is a tuple of the
  equalities of their parts, each under the parts before it: that type
  is `Value::Over`, which no term writes and the telescope reads as a
  function type. A pair of equalities met again inside its own rows is
  one.
- `cast.rs` is how a `cast` computes: by the heads of its two types and
  on its value, never on its proof, and to its value between two types
  that convert. A value holds a cast as a neutral whose head is the
  cast. Its rules compare, so `Check::weak_head` and conversion open it
  and evaluation alone does not.
- `proposition.rs` is rule 4: what a proposition holds, what a `match`
  and a field read out of a proof, and a `match` on a proof taken by its
  indices. A statement that opens a proof with a field that is no
  proposition stands only where the type expected of its sequence is a
  proposition.
- What a member with no body gives, at its arguments, is a head nothing
  opens (`Head::Member`): a field of it, a `match` on it, a statement
  that takes it apart and a call of it wait, but where its result names
  its value (`equation.rs`). Which constructor a value is of, for a
  `match`, a statement and `shape.rs`, which writes a stopped statement
  back, is one function (`State::taken`), and the branch a statement
  takes for another constructor is another (`other_arm`); whether a
  value is written with a constructor at all, for a cast and a row of
  `Equal`, is `State::constructor_of`.
- `floats.rs` is floats as values. A float literal is `from_bits(p,
  bits).x` at a closed word (`Known::FromBits`), a value form nothing
  opens; `bits_of` of one is its bits, a step of the machine
  (`View::BitsOf`). A declared function whose result is a float
  named by its bits at a closed number is the float literal of them
  (`equation.rs`), with `from_bits` found as the block states it read
  (`Stating`). The row of `Equal` at two literals is `Unit` or
  `Empty` by their bits. A call of a function the rules compute whose
  operand a rule that compares opens is opened there
  (`convert.rs`, `operands_step`, the call at the bottom of a spine
  too), and a decision on closed values
  takes the side proved or refuted by rows, tuples and negations as
  well as by the reading (`equation.rs`, `proved_closed`).
- An array is the list of its cells (`language/memory.md`, Arrays): a
  value of `Array(T, n)` is a list of `Content(T)`, and the array fits
  that list (`convert.rs`, `array_as_cells`, with `Known::Content`).
  The role `Array` states the `List` and the `Content` its cells are
  (`Known::Former`, `cells`), so the one reader of the type a `match`
  or a statement that takes a value apart takes it at
  (`Check::matched_type`) reads an `Array(T, n)` as `List(Content(T))`,
  which a run that writes writes from the `Content` and the `List` its
  driver gives by row, each mention at a site of its own
  (`Check::library_applied`):
  conversion of two `match`es, the walk, positivity, copies, rule 4,
  `shape.rs` and the checker's proof by cases ask it. The
  other way is `Primitive::Sized`, a list seen as an array with the proof of
  its length, of the type `array_length` states of it (`cells.rs`,
  `sized`; `Known::ArrayLength`), whose value is the list's: a cast of
  the array type to itself, which a rule that compares opens and a
  reader that steps a value reads through (`Check::read_through`, which
  opens bindings too). An array
  where code runs is `Primitive::Array` (`cells.rs`, `array`): its items at
  `T`, its value the list of `.Initialized` of each seen as the array
  as `Sized` is, which quote writes back as the array
  (`value.rs`, `Seen`), the constructors
  read off the type of its cells it states; one item repeated is one
  literal of the list, read a copy at a time (`LiteralNode::List`,
  `repeated`), where its count is a closed number as it stands, and a
  value evaluation does not open otherwise, its term kept as a move's
  is (`Head::Unopened`): a count a key gives is closed in each copy. A
  rule that compares opens it (`convert.rs`, `repeated_step`): to the
  literal where its count computes to a number, and to the call of
  `replicate` the block states it read where the count stays open,
  which is the list `[e; n]` is where nothing runs, so an array of one
  item at a key is the array a type writes of it. Its type is the one
  its term states.
- The cell of a local with an address is the call of `cell` and
  `end_cell` of `memory.lus`, and its mark is of type `Frame(at)`
  (`Known::Frame`, `Known::EndCell`): a part that holds a mark (a
  `Frame`, or a type with one in a field, `Check::holds_frame`) is
  taken only where `end_cell` takes its mark or where a statement opens
  it (`Made::frame`, `Check::take_place`, LUS4031), so the mark never
  leaves the frame and the count ends each cell once. `held` and
  `held_bounded` (`Known::Held`) stand only on a value the program has in hand
  (`Check::in_hand_value`, `language/memory.md`, Forgetting): a name
  held in the program, a field in the program of one, a tuple or a
  constructor of such values, numbers, lists and functions.
- `cells.rs` is a record in a cell (`language/memory.md`, A record in a
  cell): the frame of a cell type, a record or a some-type whose value is
  one, the parameters it leaves out first; what a field mentions; and
  the address of a field (`Primitive::FieldAddress`), which states its type,
  `Pointer` of the cell of the field, as a `match` states its motive,
  since no rule makes the tuple type of a field that mentions others. Its
  value is the address eliminated by the field (`Elimination::Address`),
  which holds its type, so quote writes it back as the form it was; an
  erased or `tracked` field has no cell (`NoCell`). The cut of an access
  to a record (`Primitive::Cut`) and its mend (`Primitive::Mend`) state their types
  the same way: `cut_pieces` is what the cut of an access holding a
  content gives, the access to the cell of each field in the program,
  each `tracked` field of a full content and the shell, which names in
  `taken` each such token that is not single, and both rules derive it
  and compare by conversion. A mend to the shell's content is at any
  part, each token not single the one the shell names; to another
  content it is at the whole. The tokens a move takes are held as the
  arguments of a `tracked function` are (`token_given`). A move is a new
  value, which nothing opens (`Head::Unopened`). `Known::Former` states which
  former of `memory.lus` is `Pointer`, `Access` and `Shell` (`Memory`). A
  shell names the family of the token it was cut from (`shell_parts`), and
  the cut and the mend read the token and each piece of a cell through it
  (`family_parts`), so one rule cuts an access and a token of another
  former through its instance of `Shelled`.
  `Check::address_step` is the one reader of a step of an address: the
  address of a field of the record of a constructor (`FieldAt`), a range
  of an array (`at_offset`), `retype` of
  a range of one cell to its element, that cell, a view, and any other
  `retype`, the first bytes of the cell seen at another type
  (`AddressStep::Retype`); the search reads an
  address through it (`luminus_checker`, `addresses.rs`), and a step
  added is a variant of `AddressStep` there. A
  variant in a cell is the record of the constructor its content states:
  the frame of a cell type is read at a constructor
  (`frame_of_constructor`), the cut of a content at its value's, and the
  mend at its shell's (`content_constructor`), so a mend to another
  constructor is refused.
- `tags.rs` is the value in a cell read for its tag
  (`Primitive::Tag`), the scrutinee of a `match` on an address: the
  token at the cell, an access or a shell of the family of `Access`
  whose layout keeps the tag where no field is (`tag_bytes`), looked at
  and not taken where code runs (`looks.rs`), and the value, erased,
  which is its value. The `match`
  binds its fields at `ghost` and looks at the tag in the cell
  (`SubjectKind::Taken`, `in_cell`). It trusts that the load of the tag
  gives the constructor of the content, which the model proves at the
  tag shape (`model/README.md`).
- `cell_views.rs` is a view of a cell of a some-type (`language/memory.md`,
  Views): its address (`Primitive::View`), the address and values of the
  binders the some-type leaves out, of the type it states, `Pointer` of
  the value's type at them, which asks no layout; its value is the
  address eliminated by the view (`Elimination::View`), which keeps its
  type and its values, so quote writes it back and two views compare by
  their values. The two moves (`Primitive::Viewed { into }`) take an
  access at the some-type at the view and back: an empty cell at any
  values, a full one at the values its content packs alone. The rule
  takes on trust that the two accesses are one, owed to the model. A
  move is a new value, as a cut is (`Head::Unopened`).
- `divided.rs` is the cut by field of a token of another former than
  `Access` through its instance of `Divisible`, and its mend: the same
  rules as an access's (`Primitive::Cut` and `Mend`, `through`), the
  instance in the place of the shell. It reads a family of tokens
  (`Family`): its former and where each of its binders stands among the
  former's arguments, for `Divisible` and for the family of a shell
  (`Shelled`), which `cells.rs` cuts and mends by: the family of
  `Access` with no instance (`of_access`), another through its
  instance of `Shelled`, the mend from the shell alone. The family of the instance says
  where the cell type, the address and the part stand among the
  former's arguments, so the rule reads them off the token and each
  piece and builds nothing: each piece is the family at a field in the
  program, at the part of the whole, at the field's cell, the some-type
  of what it mentions where it mentions others (`cell_stands`).
- `layout.rs` is `layout(T)` (`Known::Layout`): the layout of a type as
  a value of `Layout`, read where a rule that compares opens the call,
  as the equation of an external is (`equation.rs`, `called_value`).
  `size` and `align` are definitions of the library over it. A former of
  the backend's table states its row (`Known::Former`, `Table`); a
  vector's row names the library's `count`, which the layout computes at
  its lanes, so no place of a constructor is a count
  (`Check::lanes_counted`, `lanes_of_count`, which the checker reads
  for a literal); a
  record, a tuple type and a `type` of several constructors are laid out
  by `language/compilation.md`, with the niche of each scalar, an
  unsigned field's read from the facts among its fields by decided
  arithmetic (`Check::read_fact`), and only the constructors that can be
  built (`built.rs`). It is
  stuck where a part is, and at a `type` that holds itself in a field
  not behind an address, read on the field as declared.
- `enumerations.rs` is the types of the library whose constructors no
  shape tells apart and a rule reads by their place: `Sign`, `Width`,
  `Precision`, `Bool`, the `Integer` and `Result`, each an enum of one
  table that numbers and names them, which every rule reads through. The
  role of each type checks the library lists those names in that order
  (`luminus_checker`, `roles.rs`, `constructor_names`), and the
  structure test that each table is checked there.
- `layout_node.rs` is a node of a value of `Layout` and a kind of a
  scalar as enums (`LayoutNode`, `ScalarKind`), the one place their
  constructors are numbered and named, as `enumerations.rs` does: `layout.rs` writes a layout through it,
  `rep.rs` and the decider of `Valid` read one through it
  (`Check::layout_node`, `Check::scalar_kind`), and `known.rs` checks
  the library's `Layout` against its shapes.
- `built.rs` is rule 5 of Rules: whether a value of a type can be
  built, yes, never or not known, as a property of the walk; a `type` met
  again builds nothing. `Check::built` asks it of a type, and
  `Check::constructors_built` of each constructor of a `type` at its
  arguments; `Check::alone` (`matching.rs`) is the one constructor a type
  leaves by its indices that can be built, which an empty body and the
  search build and the search opens.
- `crossing.rs` is the C boundary: the prototype of a declared function
  that runs (`Check::crossing`), read by the walk of `layout.rs` as it
  lays each binder out (`Words::crossing`), so a C type is the layout
  with its floats told apart and an address with no pointee; what does
  not cross (`Prototype::refusals`, LUS6010, LUS6013 and LUS6015, a
  vector of other than 8 or 16 bytes at any depth) and when two
  declarations of one symbol agree (`Prototype::agrees`, LUS6006). An
  external states how many binders stand before its `...`; admission
  checks it is among the binders of a function type that runs. The
  checker runs it to report, and the backend will to write the
  prototype.
- `copies.rs` is the copies a program makes (`language/values.md`,
  Keys; `language/compilation.md`, Instances): a copy is a definition
  that runs and the value forms of its instance binders. The replay
  keeps each call compiled at value forms of its callee's instance
  binders (`replay/compiled.rs`, `Check::demanded`); when the block ends,
  each is walked with the copies it demands, each once
  (`Check::copies_demanded`, `Check::copied`): a walk of the member's
  body through its reading, at the values, asking what a copy owes (a
  constant computes, a binder that runs has a layout, a declared
  function crosses and is given no binder its declaration holds in the
  program that the copy erases, a `match` of several arms looks at no
  binder the copy erases). `replay/compiled.rs` also asks the layout of
  each binder that runs and of the result of each function that runs
  (`has_layout`, LUS6002), and so does each copy, stuck only at constants
  of the definition being no error. `Cycles` is the graph of instance
  binders of a block whose growing cycles are LUS6004, its edges read
  by `termination.rs` from each compiled call inside a cycle
  (`CycleMention::handed`). `layout` is the member the block states it
  read (`Stating::Layout`).
- `rep.rs` is `rep(T, value)` (`Known::Rep`): a value seen through the
  layout of its type, read where a rule that compares opens the call, as
  `layout` is. An integer, an address and the cells of an array are a
  word of the library, a definition stated `RepWord` that the block
  states it read (`Stating`) and whose type at the call is compared
  with the one `rep` states, by shape; a byte is the list of itself; a
  record is the tuple of `rep` of its fields with bytes; a value of
  several constructors, where it is one, the side of its constructor.
- `rules_in_force.rs` is the rules of computation in force somewhere: `Rule`,
  read off the type of a lemma, a list in its left side read as its
  constructors and a binder the left side does not name a condition; a
  lemma to `Gives(G)` is a rule of the goal `G` (`Known::Gives`,
  `Rule::of_a_goal`), with no right side, in the tree of the rules with a
  condition, which the driver of goals reads and no conversion does; and
  `Rules`, a persistent map from a head to a discrimination tree of the
  left sides on it, with a tree of its own for the rules with a condition,
  which no conversion reads, and the statuses each rule of the file ends
  under (`Rules::statuses`). `InForce` is the rules in force for the
  block in work, data its driver gives the check before a rule runs
  (`Check::rules_in_force`): the rules of the file, and the rules of the
  module of each block of another file by the address of the block,
  since a rule is stated in the file of its head. `computation.rs` reads a stuck call
  by one: `Check::weak_head` and conversion share the step, which asks
  the first call opened on the way whose head has a rule. The tree only
  proposes; the call is compared with the left side at the values found
  and is then the right side, both read under the mention of the lemma
  that the block in work states it read (`Check::stated_mention`). A
  match that meets an unsolved unknown waits, and the comparison is
  stuck. `Check::conditional_matches` is the same walk of the tree of the
  rules with a condition, every leaf kept, for the decided procedures,
  each position a left side names a call at read as every member of its
  class where the caller gives the classes it found (`Classes`);
  no block states such a rule (`admitted.rs`, `Stated::of`).
- `rule_stands.rs` is what LUS2051 asks of a lemma that states a rule:
  the recursive path order with a status for each member, the open ones
  of the file tried each way, the critical pairs with the rules in force,
  and the join with the definitions; of a rule with a condition, only
  that each condition is a proposition. Whoever proposes a block runs it,
  with the order of the definitions and the rules in scope, once the
  block is frozen, and no rule reads its search.
- Evaluation is one machine with its stack in the heap (`evaluate.rs`,
  `Pending`): what waits for a value is an entry of at most 40 bytes,
  and `evaluate`, `force`, `weak_head`, `unfolded` and `eliminate_value`
  are entries of one loop. Nothing of evaluation nests on the stack of
  the thread, and its bound is `Limits::steps`. `apply`, `scrutinize`,
  `sequence_from` and `field` are each the one text of their rule and
  are given a forced value. The cell of a neutral holds the neutral
  with its head opened one step, which reads no variable; towards a
  weak head a neutral that eliminates an elimination waits on the stack
  while what it eliminates is opened, and what its elimination then
  gives is an answer of the region (`Region::through`), kept with what
  it read. A rule of computation reads the calls
  opened on the way through both, and through a step taken again where
  it read a refinement and so kept no cell (`computation.rs`,
  `read_until`).
  Conversion is a machine of its own, a loop over a stack of rests in
  the heap (`convert.rs`, `Rest`): a rule that compares several pairs
  pushes what it does once a pair is answered and asks the pair, and
  the stack is taken last in, first out, so the reading of a pair's
  answer is a span of what the region notes and no rest holds what it
  read. Its pairs are a telescope, taken first to last: a later pair is
  typed only where the ones before it are one.
  Conversion opens a value that waits through a spine to its weak head
  in one pass, and a call one step (`convert.rs`, `opened_side`). A
  spine of calls and projections whose head is a variable with no value
  or an unknown not solved waits on its head, which every level holds,
  and no rule opens it (`State::waits_on_its_head`); any other neutral
  that nothing opens is kept as waiting while what it read holds
  (`Region::stuck`), its levels below marked with it whatever rules are
  in force on its head (`spine.rs`, Whole), so a spine that waits is
  walked to its head once and not once a level.
  A rule that computes a new form adds a case to `enter`, and where the
  form waits for a value, a variant of `Pending` with its case in
  `resume`; it never calls `evaluate` or `force` from inside the machine.
  What waits and what a neutral eliminates are one thing: a variant that
  can meet a value which waits has an `Elimination`.
- A term in an environment has one value in a check, its suspension
  (`Region::suspended`; `evaluate.rs`, One value of a term). A part
  holds it (`Typed`, `Check::value`); a term a rule evaluates outside
  the machine is forced through it (`State::evaluate`); the machine
  reads it at the subject of a projection, the function of a call and
  the scrutinee of a `match`, and makes none there. A forced value is
  kept only where nothing read rests on a refinement or the position
  (`Region::keep_forced`); one headed by an unknown is that unknown,
  read through its solution. So an environment must fix its values: a
  frame is given each value once, and `Telescope` is neither `Copy` nor
  `Clone`; a walk over binders that binds walks a telescope of its own
  (`Check::telescope_anew`). A member is one value under its mention,
  wherever it is mentioned (`State::member`, `rigid_member`).
- Every other walk that nests once for each level of what it reads
  goes through `Check::nested` or `State::nested`, which run the level
  on a stack that grows (`luminus_structures`, `GrowingStack`).
  `Limits::stack` is the bytes it may grow to, and a walk is refused
  past it with `Bound`. A new walk that nests calls `nested` once in
  each cycle of its recursion; one that only reads data, with no rule
  to run, loops over a stack of its own. A level costs what its
  functions keep on the stack, 3.5 to 21 kilobytes in a build that is
  not optimized and about a third of that optimized, so each form of
  `infer_form` and of `check`, and each part of the rule of a call, is
  a function of its own.
- A comparison that reads shapes and no level runs inside
  `levels_aside`.
- `positive.rs` is positivity, asked of the formers of a block together
  once each is declared: one read of the value of each field, with the
  parameters a `type` or a definition uses only positively found as the
  greatest set that reads so, a declared former read by the polarity its
  declaration states of each binder, and no type of the block in an
  index.
- `mentions.rs` answers whether a value mentions a variable or a member,
  as written: a closure is read by its term and by what the term reads
  of its environment. Unification, positivity and a driver that solves
  an unknown ask it.
- An environment shows at least one value of its frame, so one scope is
  one environment (`value.rs`).
- An unknown is read in an environment: its value holds the environment
  cut to the binders it was made under, and its solution is a term
  evaluated there.
- `shape.rs` reads a value one level deep, and a body that is a sequence
  statement by statement, for whoever writes a value back as a term. No
  rule reads a value that way.
- `ends.rs` is the end of a statement and of a block. A statement ends
  in one function, given the body of each definition it wrote
  (`Check::statement_ends`), or failed (`statement_fails`): the rules
  write the bodies, settle the count of uses, keep the logs under the
  member whose body they began first in it, and give back what the
  logs hold for the searches of the checker; a body written again
  drops what the first walk logged of its definition. A block ends in
  `Check::block_ends`, which runs once every judgment it owes there and
  answers what each refused (`BlockEnd`), and `Check::admit`, which
  takes that answer and the check by value: it refuses a block where a
  judgment refused, where something changed since the judgments ran
  (`Writer::changes`), or where a statement that failed left a member
  (`Check::failed`), and freezes and admits the rest. One the checker
  said an error about ends as given up (`end_given_up`). What the
  checker searches and proposes it states through a function of
  `Check` whose doc names the judgment that holds it: how a cycle ends
  (`close_cycle`), whether a definition is an action (`state_acts`), a
  name the rules know (`state_known`, held at once). These, the rules
  of a declaration, and a few that state no theory (a name, an import,
  a member reserved, where the writer stands, a budget) are the only
  ways the checker writes; it reads the writer through `Check::writer`.
- `Admissions::admit_shape` admits a block that is its shape, a `type`
  that nothing binds: one block for each shape and what the proposer
  adds to the key (`held_shape` finds it), in a table shared as the
  admitted blocks are and frozen with them, so the first block of a
  shape admitted is the one every module gets. A refused block is not
  kept.
- `Admissions::admit_block` admits a block its check wrote, and is
  with `admit_shape` the only maker of an `Admitted`; each is reached
  only from a check that ended (`ends.rs`). It walks nothing:
  every block the block imports stood, what it states it read in a role
  is what the rows its rules asked answer, and it states the levels its
  check kept, which stand with the ranks found (`check_table`). It takes
  the block before it is shared, since the block states its levels, and
  gives it back shared; the admissions of the threads of a run
  (`Admissions::beside`) admit into one set of blocks.
  `Admissions::finish` freezes that set (`AdmittedBlocks`), and
  admissions `over` it admit into a set of their own and read the frozen
  one beneath, with no lock: a later run stands on the blocks of an
  earlier one, and its own go with it.
- A check owns a `Region` (`value.rs`): the values, the pairs found equal
  and the types found. It is cleared between checks and no value outlives
  its check. `Check::checkpoint` and `rollback` are the state of a check
  to come back to, whatever ended the walk since, a refusal included:
  the region by the lengths of its tables and the trail of its cells,
  the logs of the count and of the mentions by their lengths, and what
  nests by a copy. Each struct of the check names every field there
  (`Count::mark`, `Recursion::mark`, `State::mark`,
  `Region::checkpoint`), so a field added does not compile until it says
  how it comes back. The steps spent stay spent, and the blocks read
  stay read, since the answers kept by block are keyed by their source.
  A checker gives up an attempt with it.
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
  names a value dropped. `Tuning::collection` says when a collection
  runs and changes no answer: the programs of `tests/` and the tests of
  the checker are checked again with one at every turn, and with one
  at every turn it may run at, and must say the same.
- `Limits` holds the bounds of a check, which only refuse, each a
  `Budget` of the run that `Wrong::Bound` names, and its `Tuning`, which
  changes no answer. A check spends them one definition at a time:
  whoever drives it calls `Check::within` as each begins, with the run's
  times the `budget(n)` the block states on the member
  (`Stated::budget`, `Limits::times`). The tuning is when a
  collection runs, the sizes of the stacks a walk grows, and the
  shortcuts (`Shortcuts`), each read at the one place it is taken. A shortcut that is off takes the
  plain path it stands for, and the programs of `tests/` are checked
  again with each off (`luminus_cli/tests/runner`). A new memo or a new
  shortcut gets its switch there.
- What the region keeps to answer again is an `Answers` (`answers.rs`):
  the pairs found one, the types of terms and of values that wait, what
  an elimination gives through a spine, that a neutral waits, and what
  the walk of a type found. An answer is kept only through
  `Answers::keep`, which takes what its reading read (`Reads`, made by
  `Region::reads_since`), and is read only through `Region::answer`,
  which tells the reading in work what it rested on. It lasts the check
  where it read nothing that may change, lives in the innermost
  refinement it read, goes when the position moves where it read a
  member of the block in work, and, where more knowledge may change it
  (`Waiting`), hangs on each unknown it met and is not read under a
  refinement that came in after it. A memo states its kind by its type,
  so a new one cannot leave out what may change.
- The cell of a neutral holds one step, or, once an opening ended at a
  value that is no neutral with nothing read that rests on a refinement,
  that value (`NeutralNode::whole`). A step whose evaluation read what a
  refinement gave, or a member of the block in work, is no cell at all,
  since a cell outlives the refinement and a move of the position: a
  definition opened where its cycle is whole would otherwise unfold
  through its cell at a position where it is not, and a walk may go back
  from the position where every cycle is whole to that of a body. An opening takes a `Since` where it begins, and evaluation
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
  (`refined_reads`), and the reads of a member of the block in work,
  which rest on the position (`positional`, written by
  `State::declaration`, `is_action` and the unfolding of a definition of
  the block). A reading begins with `Check::reading_starts` and ends
  with `rests_on`, `read_under`, the deepest refinement in force it
  read, where what it found holds, or `reads_since`, all it read, which
  an answer is kept with; nested readings save nothing. That two values differ whatever is solved later is made
  by one function (`convert.rs`, `different_after`, the only maker of
  `No`), from the reading of the turn of conversion in work: the pair of
  the turn, blocked, where it met an unknown not solved yet. A probe of a
  turn that only accepts, and a comparison tried first and passed over,
  take back what they read (`Region::unmet`), since the answer comes of
  what follows; one that forgets leaves the difference blocked, never
  wrong.
- A rule refuses with a `Wrong`, and never panics on a term: a term that
  cannot be typed is `Malformed`, and the bounds of a check give `Bound`.

## What the rules cover

Sorts, function types with the defaults of their binders, functions,
functions with no value, calls, definitions and their unfolding,
types with parameters and indices and their constructors, `match` with
the refinement of its branches by the unification of indices, a default
branch, a statement that takes a value apart, positivity, sequences of
statements, tuple types, tuples, projections, and eta of functions, of
records and of types of one value. The class of a type, the marks, the
three kinds of function, the count of uses of every local, the erased
fragment, and rule 6 of Rules: a definition that is an action by its type
or by what its body mentions, the verdict of a call, a call through a
function value that is not known with its two exceptions, and a new value
that a statement names. Universe levels: the level of a sort, of a
function type and of a tuple type, fit against conversion, a `type` at
least at the level of each field with its sort defined as their `max`,
instances at each mention, variance and two mentions that are one, the
lowest level as an end of a fact, and LUS2006. A type belongs to a marked
sort by its class. Termination: the list each definition goes down by,
pieces read by value, cycles of definitions, and when a definition
unfolds inside its block.
Keys, constants of a sequence and the values of the top level are
there: closed, computed to a value form, a key called through, a key
out of its place. Not there yet, of rule 6: a local with an address. What a binder its type
calls through is given ends (`CalledThroughMayNotEnd`). Of
levels: the
levels of the program, which need a cell of static memory to name one;
a level "only in a proof" is told where the term is in a type of a
`type` or of an `external`, in the body of a member that gives a proof,
in what such a member is called on, and in the proof of a `cast` and in
an `ap`. Of positivity, a
declared former reads each argument as its declaration states its
polarity (`Declaration::External`), and holds nothing being defined in
one it does not name; admission checks a polarity is stated only of a
binder of a sort. Of termination: `unbounded` and what may not
end; a function in a body that calls itself, whose term is that of a
`loop`. Of conversion and equality, there: propositions and the
conversion of two proofs, lemmas, tokens, two `match`es that wait, `Equal`
by rows, at a sort too, `cast` and `ap`, a `match` on a proof by its
indices, the hypotheses of a branch, a class of a quotient, the equality
of two and a `match` on one that gives data, and rule 4. Not there yet: a
cast on a constructor of a `type` with an index whose indices do not
convert, which waits, but for a field of it (`cast.rs`, `cast_projected`); what an `Equal` stands for kept across its
openings.
The rules of computation are there, a number in a left side, a list
written in one and a closed `Natural` read as a constructor included, and
rules with a condition, which conversion does not read. Numbers are there: a closed `Natural` in
binary, the functions of the library computed on it, a number more
than a value, integers of a fixed type and lists as values, the
arithmetic of conversion and the row of `Equal` at an integer type.
A declared function whose result names its value computes on literals.
Decided arithmetic over the `Natural` and the `Integer` is there: the
goal forms, sums, products as monomials, truncated differences and
halves as guarded facts, the operations of the `Integer`, quotients and
remainders by a literal and by a term, the minimum and the maximum of
the `Integer` in their cases, the facts of products as a step of the
certificate with the products it names first, and records of facts.
The range of a number of a view and
the hypotheses the checker makes of two values of a type with a view are
hypotheses it writes into the term, calls of lemmas over the view, which
the rule types as any other. The hypotheses the checker makes by the closure of decided equality are
proofs it writes into the term, typed as any other. Decided
arithmetic over a fraction type, `Part` and `Rational`, is there: its
atoms, orders, equations, the functions of it stated, closed values and
values over a field of another fraction type; a closed value is a
rational coefficient, and a form is made whole by the least common
multiple of its denominators.
The layout of a type and its niches are there, and `rep` by it but at a
float, a vector and `Unaligned`, and floats as values
with their row and their arithmetic on literals, and arrays as
values, a list of cells each.
