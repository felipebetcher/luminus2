# Copies of one piece of knowledge in the compiler today

What is held twice, at `main` `b01192aec`: across the line between what
proposes (the checker's crates) and what decides (the layers of the
rules, the count among them), and inside one side where the a2 rows of
`history.md` point. A copy here is two places that can disagree about
one fact. Two readers that call one function are no copy. A proposal
the rules check is no copy, unless the proposer also decides.

## Bottom line

Since: copies 2, 3, 7 and 8 are one implementation each, and their
entries below say what is true at `main` after `plan.md`'s task "Four
copies are one function each". The rest of this file is as it was
found at `b01192aec`.

- Eight copies stand today. Four cross the line, three are inside the
  checker and one is inside the count.
- One of them carries most of the record: the search's index of the log
  (`luminus_checker_state/src/path_index.rs`) reads the paths of a
  statement a second time, beside the count's own reading
  (`luminus_rules_use_count/src/replay.rs` and `replay/uses.rs`). 9 fixes changed
  the index; 6 of them were where its reading and the count's parted.
  The other seven copies have one fix each or none.
- Every reader of "spent" and "live" in the checker goes through that
  index: 30 functions in 5 crates. None asks the count, because the
  count answers only for a finished statement. So the 30 are one copy
  behind one door, not 30 copies.
- Three of the four copies across the line exist because `luminus_rules`
  passes the data of an answer up and not the function that reads it.
  The engine of the count, the reader of a goal's head and the meaning of
  an escape are private or `pub(crate)` below, so the checker wrote its
  own.
- What keeps a wait is a choice made at 31 functions. Nothing in the
  types makes a wait reach one of them. The only check is at run time,
  at the three tops of a statement, where a wait that reached them is
  LUS9003. 8 fixes were waits that reached a top; each added a keeper, or
  moved a question to where its answer is known.
- Most of what the facts proposed is no copy. Of the 14 pairs of
  similar bodies across the line, 6 are the two drivers of one rule
  (`luminus_rules_typing/src/forms.rs`: "a rule is written once and has two
  drivers"). The strongest pairs inside the checker share a recipe, or
  call the one reader of a question.

## How this was made

`copies.py` reads the fact base of the structure tool
(`compiler/target/structure/facts.sqlite`) and prints five lists. Run it
after the tool has built the base; its top says how.

1. **Bodies that name the same functions of the rules.** Each function
   is the set of functions and constants of the deciding crates it
   names. Pairs are compared by a cosine weighted by how rare each
   callee is. A pair in one file, or where one names the other, is left
   out. 14 pairs cross the line and 77 are inside the checker.
2. **One name, two functions** in two crates, kept where the two share
   two callees or the name asks a question (`is_`, `has_`, `holds_`,
   `may_`, `can_`): 23 names.
3. **Fields that mirror**: 6 pairs of structs.
4. **The readers of spent and live**: 30 functions.
5. **The ways up to a top**, with and without a keeper on the way.

I read the code of: all 14 pairs across the line; the 8 strongest pairs
inside the checker; every name of list 2 that asks a question, and 12
more of the 298 names the unfiltered run gave; the 6 field pairs; every
a2 and unkept row's commit body; and the files each copy below is in. I
only counted the other 69 pairs inside the checker.

Where each copy came from:

| Copy | Found by |
|---|---|
| The index of the log and the count's reading of paths | reading: the co-change pair of `history.md`, then the index's own top, which says it reads "as the replay reads it" |
| The meaning of an escape | the facts: list 1, first run (0.96), before calls between the pair were left out |
| The reader of a goal's head | the facts: list 1 (1.00) |
| Which unknowns count | the facts: list 2, and the row `bb8eec506` |
| A role's former applied, and the library member a role names applied | `duplicates.md`, checked at `main` |
| Taking up what woke since a mark | `duplicates.md` |
| What enters a constant standing, in the count | reading: the row `3fa309250` |

## The copies

"Owner" is the place whose answer the text of the language is checked
against. "In step" says what keeps the two alike today. "Rows" are the
fixes of `history.md` on the copy.

### 1. The reading of a statement's paths, in the search and in the count

- **What.** Which uses of a local stand on the path to a point, and so
  what is spent there and what is live. This includes the uses in a
  branch no value leaves, an end placed by `Placed`, a use of any part
  of a record, a field bound by a pattern, and the order of a part
  walked later.
- **Places.** `luminus_checker_state/src/path_index.rs`, `Index` and
  `spent`, `spent_before`, `spent_through_field`, `opened_into_names`,
  `later`, `on_the_path` (939 lines). The owner is
  `luminus_rules_use_count/src/replay/uses.rs`, `Uses` (the slot of each local,
  records by fields), on the engine of `luminus_rules_use_count/src/replay.rs`
  (where control gets in, `never_returns`, records read where placed).
- **In step.** The two are fed by the same events: the index reads the
  log the rules write. Whether the index read the log as it stands now is
  checked at every question, by stamps (`Check::log_kept_through`). What
  an event means for a path is kept in step by nothing but the replay of
  the finished statement, which refuses a token used twice or left. A
  wrong answer of the index is then a refusal of a right program (the
  index's top says so), named at the token, not at the index.
- **Why.** Order: the count judges a statement once it is finished, and
  the search asks inside the statement in work. Cost is the second
  reason: a question costs the uses of one local, where a replay costs
  the events of the statement.
- **Rows.** `ee1884c27` (a branch no value leaves), `2ed7fde87`
  (`Placed`), `06307e358` (a use of any part spends), `fb86556bc` (a
  field read before its record was opened), `a721aece3` (a dead branch
  at a mark), `f128cd92f` (the refutation of an end logged after its
  branch). Three more changed the file for other reasons: `1d1707ec3`,
  `83a463708`, `1c6d69858`.
- **A cache.** The index is a cache of the log. What keeps it honest is
  that it reads the log first at every question and undoes what it took
  past what still stands. That is a dirty bit over a prefix, Make's kind
  in Mokhov, Mitchell and Peyton Jones' terms (Build Systems à la Carte,
  ICFP 2018, §4.2.1): sound, and it records no dependencies per answer,
  since it stores no answer. It has what "An answer keeps what it
  depended on" asks for the events. It has nothing for the meaning of
  the events, which is the copy.

### 2. The meaning of an escape. One implementation.

- **What.** Which refusal a writing that escaped is: `OtherType` is
  `Given::Type`, `OutOfScope` and `Occurs` are malformed, `Waits` is a
  wait.
- **Place.** `Refusal: From<Escape>`, beside `Escape`
  (`luminus_rules_typing/src/kernel/readback/quote.rs`). The writer's rule of
  a solution maps with it (4 sites of `writes.rs`); the checker's
  `Stop: From<Escape>` goes through it and then `Stop: From<Refusal>`,
  so a wait is `Stop::Waits` by the one place the checker reads the
  rules' wait. `Stops for Escape` and 4 sites of the checker's crates
  read `Stop::from`. No crate above names `Given` through the facade
  now, and it re-exports it no more.
- **Before.** Two: the writer's `escaped`, private, and the checker's
  `escaped`, `pub`, read by 5 sites.
- **Rows.** None.

### 3. The reader of a goal's head. One implementation.

- **What.** How the head of a goal is read a step at a time: where a
  value met stops the reading, and where a function type is opened.
- **Place.** `luminus_rules_conversion/src/types/goals.rs`, `goal_head`,
  re-exported by `luminus_rules`: a free function generic over the
  holder, given the way it lends `Converting` at each step, so `stop`
  and `open` are given what each reader reads with. The rules call it
  through `Converting::goal_head` (3 sites); the checker through
  `HoldsChecker::read_goal_head` (8 sites), which lends its holder.
  The step it is made of (`goal_reading`, `goal_read`, `GoalRead`) is
  `pub(crate)`.
- **Before.** Two: the same loop in conversion and in
  `CheckerLayer::read_goal_head`.
- **Rows.** None on this loop.

### 4. Which unknowns count as open

- **What.** Whether a value holds an unknown that matters. The checker
  leaves out an unknown whose type is a proposition. Conversion leaves
  out also one of a type of one value (`compared_unknown`), and it has a
  third, `holds_unknown`, that leaves out nothing.
- **Places.** `luminus_checker_unification/src/token_requests.rs:288`,
  `holds_unknown`, read by `is_open` and 4 sites of the requests.
  `luminus_rules_conversion/src/mentions.rs:220`, `holds_compared_unknown`,
  and `:197`, `holds_unknown`, which 10 sites of the checker reach as
  `check.holds_unknown` through the chain of layers. All three walk
  `unknowns_held`.
- **Owner.** Conversion's `compared_unknown`, whose comment says why an
  unknown of a type of one value changes no comparison. Whether a
  request's "open" is that question or its own is not written in
  `language/tokens.md` as far as I read it.
- **In step.** Nothing. The same name names two answers, and the free
  function of the checker is not on the chain of layers, so rule 15 of
  `conventions.md` does not see it.
- **Why.** No reason found.
- **Rows.** `bb8eec506`: two functions of `token_requests.rs` disagreed
  on whether a proof counts.

### 5. Whether a value is a role's former applied (inside the checker)

- **What.** A value's head is the member that plays a role in this run.
- **Places.** One owner, `luminus_checker_state/src/roles.rs`:
  `played_call` for a value (rigid, a definition that waits, or a member
  with no body that waits) and `plays` for a member already read. The
  askers read a value through it (`library::library_call`, and
  `former_call` at the weak head for a former's role). `Played::is` is
  private to `roles.rs`, so no reader can compare by hand.
- **In step.** Yes.
- **Read, and no copy.** Whether a value is a constructor of the type
  that plays a role (`.Initialized(v)` of `Content`, a constructor of
  `Result`, `luminus_checker_propositions/src/contents.rs`) is another
  question, and reads `Played::in_block`. Readers that read a member by
  a reading of their own and ask `plays` (`termination/fuel.rs`,
  `termination/waits.rs`, `loops/calls.rs`, `places/cells.rs`,
  `addresses.rs`, `decisions.rs`) ask the owner of the comparison; each
  reads a declared former, where its reading and `played_call`'s agree.
- **Rows.** None.

### 6. The library member a role names, applied (inside the checker)

- **What.** The member that plays a role, applied to values, as a value.
- **Places.** One lookup, `CheckerState::played`
  (`luminus_checker_state/src/roles.rs`), which each reader calls by its
  kind: `needed` (LUS1004 naming the form), `offered` (the reader says
  what none means) or `proved` (by a role whose row names it).
  `luminus_checker_unification/src/library.rs` applies the member found
  (`applied`, `offered_applied`). No copy is left.
- **In step.** Yes.
- **Rows.** None.

### 7. Taking up what woke since a mark (inside the checker). One implementation.

- **What.** The policy of a drain: stop where the run holds what is
  woken, else take up each ready step until none is.
- **Place.** `luminus_checker_state/src/unknowns.rs`, `drain_since`,
  beside `next_ready`, generic over the holder: each crate gives the
  steps of its own and below to take up, and says what taking one did
  (`TakenUp`): a step, a walk (the mark goes back to the first woken), or
  a step kept because it still waits. Its callers are the three crates'
  `drain_since`, read by their `part_ends`, the stages' `drain` and the
  walk's `drain` and `drained`.
- **Before.** Three: `woken.rs`, `stages.rs` and `steps.rs`, equal but
  for the view and who takes a step up; the walk's had the two
  additions the loop now has.
- **Rows.** `78b570d28`: a walk a stage woke at the end of a statement
  was taken up by no one.

### 8. What enters a constant standing (inside the count). One implementation.

- **What.** That an `EnterSubject` of a value the checker computes
  enters a constant standing, as an `EnterConstant` does.
- **Place.** `luminus_rules_use_count/src/replay.rs`, `enter_constant_at`, which
  the engine calls for both events, and which keeps the outermost
  standing with its type and what it computes (`Computing`). The analysis
  `Compiled` reads its type there, and `Paths::computes`, read by
  `Closed`, what it computes.
- **Before.** Two readers of the event beside the engine: `Compiled`
  matched the two events itself, and `Paths::computes` read only
  `EnterConstant`, so a subject answered none where the engine entered
  `WhereFree`. Its one reader takes the two alike, so no answer moved.
- **Not a copy.** `Closed`'s `constant_whole` still reads the event,
  for what the engine does not hold: the value computed, its place, and
  `Content`, the content of a cell of static memory, judged by its form.
  The engine enters that content as `WhereFree`, so where the type held
  is `ghost` it enters no standing and nothing judges the content. The
  difference is written at both places. Whether such a cell can be
  written I did not settle.
- **Rows.** `3fa309250`: `compiled.rs` read only `EnterConstant`.

### By why each exists

| Why | Copies |
|---|---|
| Order | 1 (and cost) |
| A view of another shape | 3, 7, 8 (one implementation now) |
| Reach | 2 (and 3 in part; one implementation now) |
| No reason found | 4, 5, 6 |

### Read, and no copy

- **The two drivers of one rule.** `split_driven` (`checker/rows.rs` and
  `typing/forms.rs`), `binders_driven` and `binders_walked`, `parts::driven`
  and `parts_driven`, `checked::steps` and `driven`, `function_drivers::driven`
  and `check_function`, `cases::matched` and `split_driven`. Each rule
  owns its steps and checks, and the checker gives the parts.
- **A proposal the rules check.** The checker's termination
  (`checker_state/termination.rs`, `Call`) finds the lists from the
  mentions the rules logged (`typing/termination.rs`, `CycleMention`),
  and the rules compare each call with them and search nothing.
  `gives_a_sort` and `former_binders`, `into_view` and `view_stands`,
  `constructor_head` and `Quote::array`, and `exclusion` and
  `is_allocator` read different things with the same steps.
- **Gone since a fix.** The hole read by the search and by the rule:
  since `4d38c3e66` the search calls the writer's `closed_goal`. I read
  the bodies of 17 of the 29 a2 fixes. 16 made the second reader ask the
  first. `3fa309250` made the copy agree in place, and that copy is
  copy 8.
- **One function called many times.** The end of a member:
  `failed(member)` and `body_at_declared` are the rules', called at 15
  sites of 4 files of `luminus_checker`. The co-change of `local.rs` and `measure.rs` is
  that protocol, not a copy. `checker/writes.rs` asks the count's
  `may_write`. `rows::pattern_value` and `valid::record` (0.82) both
  call `constructor_fields_of`.
- **A recipe written twice.** `cases::written_in_front` and
  `mend::built_in_front` (1.00), `loops::join_in` and `Rows::join_in`
  (0.92): each writes a part in front, or a join point, by the same
  calls of the rules. Each step is the rules'.
- **One name, two questions.** `has_cell` overlaps in part: both ask
  the class, and the checker's adds whether an address of the binder is
  taken, which is its own choice. I did not settle whether its "where
  nothing runs" and typing's `Ghost` mark are one fact. `is_fact`,
  `is_mismatch`, `is_arithmetic`, `is_whole`, `is_zero`, `view_of`,
  `may_write`, `kind_asked`, `bound_constant`, `held_at`, `read_back`,
  `logged` and `count_finished` are each a different question, or
  call the owner.

## The options, counted

For each copy, four ways out, and what each touches. A line count is
the lines of the copy that would go.

| Copy | The owner exposes it, the copy goes | Made from the owner where it is read | A refusal names the disagreement where it starts | The knowledge moves into the owner's crate | I would take |
|---|---|---|---|---|---|
| 1. Paths | The count answers "spent on the path at this point" for the statement in work. `replay.rs` (1531) and `uses.rs` (929) run on a prefix, with parts walked later placed at their mark. `path_index.rs` (939) goes; the 30 readers keep their calls. | The index becomes an analysis of the engine fed the log as it grows: the meaning of an event is the engine's, the stamps stay. Touches `replay.rs` (`Analysis` made visible to it) and `path_index.rs`. | At the end of the statement, each answer the index gave is compared with the slot the replay holds at that point. The index logs its answers with their point. Touches `path_index.rs` and one hook of `uses.rs`. | The index moves into `luminus_rules_use_count` beside `uses.rs`; `luminus_checker_state` keeps `StandingAt` and `Point`. Touches 2 crates and the facade. | The fourth, done as the second: the index is the count's own analysis of a statement in work. |
| 2. Escape | The writer's `escaped` is made public and re-exported by `luminus_rules`; the checker's is `Stop::from` of it. 2 files, 1 line of the facade, 8 lines go, 3 callers unchanged. | — | — | — | The first. |
| 3. Goal head | `goal_head` is made generic over a holder that reaches `Converting`, which the chain of layers already does. `goals.rs` (1 signature), `layer.rs` (30 lines go), 8 sites unchanged. | — | — | — | The first. |
| 4. Unknowns | Conversion gives one walk with what it leaves out as an argument (nothing, proofs, proofs and one value). `mentions.rs`, `token_requests.rs` (4 sites). | — | — | — | First settle in the text which question a request asks, then the first. |
| 5. Role's former | Done: every reader asks `played_call` or `plays`; `Played::is` is private. | — | — | — | Done. |
| 6. Library member | Done: the readers call the one lookup by its kind. | — | — | — | The first. |
| 7. Drain | One `drain_since` in `luminus_checker_state` beside `next_ready`, given the layer's way to take a step up. 3 files. | — | — | — | The first. |
| 8. Constant standing | — | The engine tells an analysis the standing it entered; `compiled.rs` reads no event for it. `replay.rs` (`Analysis`), `compiled.rs`. | — | — | The second. |

A dash is an option that adds nothing: the owner is reachable and
cheap, so a copy kept or a refusal at run time would only keep the
copy.

Matita shows the first way for a copy of the first kind. Its kernel
takes metavariables as opaque constants, so the refiner calls the
kernel itself for guardedness and positivity, and the paper says this
shrinks the refiner (Asperti, Ricciotti, Sacerdoti Coen and Tassi, "The
Matita Interactive Theorem Prover", CADE 2011, §1). The count that
answers for a statement in work is that move. Both copies of the paths
already cite one paper for their account, Cervesato, Hodas and Pfenning
on the input and output context of linear logic programming.

## The two rules of the history, made concrete

### Every wait has a keeper

Where the keepers are today (`compiler/architecture.md`, Unknowns, and
the fact base):

| Keeper | Where | What it keeps |
|---|---|---|
| `steps::postpone` | 14 step kinds of the walk (`expression.rs`: `project`, `call`, `sort_waits`, `match_on`, `check_form`, `unapplied`; `literals.rs`: `number`, `float`; `loops::jumped`, `meetings::met`, `operators::waits`, `places::walked_from`, `statements::block_value`, `decide::decided_of`) | the step and its parts walked, with its place |
| `waiting::keep` | the requests of the search for tokens | the token chosen, its moves' place |
| `find_among` | `find`, `answered`, `answer_at_end` | a request whose proof waits, taken back and kept in a place |
| `stages::pressed` | 6 boundaries: `call_loop_at_entry`, `measure::decide`, `meetings::pressed`, `answer`, `find_among`, `decided_for_the_block` | an unknown pressed where the text names an end |
| `checker::failing` | a part that may fail | a wait passed up with what the walk did kept |
| The drains | `steps::part_ends` (4 callers), `woken::part_ends`, `stages::part_ends` | what woke, taken up at the end of a part |

That is 31 functions. `luminus_cli/tests/structure.rs`, `WAITS`, lists
77 functions that may name a wait (82 entries, under `Stop::Waits`,
`Refusal::Stuck` and `Escape::Waits`), each with its reason: the
keepers, and the readers whose answer the text gives there. It checks
who names a wait. It does not check that a wait reaches a keeper.

The ways up that reach none: a step gives `Stop::Waits` and `?` passes
it up. A wait no keeper takes reaches one of three tops,
`definition::statement_ends`, `root_module::defined` and
`statements::statements_and_value`, which call
`luminus_checker_report/src/blame.rs`, `blame_ended`: LUS9003, "the
compiler did not wait for it". Of the 2,148 functions of the checker's
crates the tops reach, 1,987 have a way up with no keeper on it. That
is an upper bound: the facts do not say which function can give a
wait. It says that keeping is a choice made at each of the 31, not a
property the types give. The check is at run time and at the top, not
where the wait starts.

The record agrees. The 8 unkept rows were each such a way up:
`45ed64e2a` added a step kind (`Step::Type`) to `postpone`,
`78b570d28` a drain at the end of a statement, `04ba6503c` a press at a
boundary, and `3caccb6ff` the keeping in `failing`. The other four,
`bbdea1e1f`, `7a4db8465`, `f855f02ea` and `5865608b7`, add no keeper:
they move the question to where its answer is known.

### The checker reads what is spent and what is live from the count

It does not today. Every reader of spent or live in the checker's
crates reads the search's index (copy 1), directly or through
`unify::live_held`, `live_tokens` and `spent_whole`: 30 functions, in
`luminus_checker` (meetings, loops, writes, paths, call), the asking
layer (heads, unify), the tokens (called, waiting, request, mend), the
search (`token_facts::together`) and the state (`failing`). `copies.py`
lists them. None asks the count. The count answers two neighbouring
questions that the checker does ask: whether a local is in hand by its
class (`in_hand`, `in_hand_value`, read by the search) and which locals
a lambda would capture (`made_outside_lambda`). It has no question of
what a path spent. `loops::used_once` asks conversion's `held`, the
owner of the class.

So the rule is broken in one place, and the place is the copy with the
most fixes.

## What it says of the crates

The checker's crates reach the rules only through `luminus_rules`.
That door passes types and questions of `Check`. Three of the four
copies across the line exist because the door passes the data of an
answer and not the function that reads the data:

| Copy | The answer is in | Exposed through the door | Not exposed | Direction of the fix |
|---|---|---|---|---|
| 1. Paths | `luminus_rules_use_count` (`replay.rs`, `uses.rs`) | the events (`LoggedEvent`, "what a reader outside the rules read of an event") and the stamps | the engine and its analyses (`trait Analysis`, private) | the reading moves down into `luminus_rules_use_count`, and a question goes up through `luminus_rules` |
| 2. Escape | `luminus_rules_writer` | `Escape` | `escaped`, private | `luminus_rules_writer` → `luminus_rules` → `luminus_checker_state` |
| 3. Goal head | `luminus_rules_conversion` | `GoalRead`, `GoalHead`, `Opens`, `Stops` | `goal_head`, `pub(crate)` and bound to `Converting` | `luminus_rules_conversion` → `luminus_rules` → `luminus_checker_state` |

Copy 4 is reachable: the conversion's predicates are public and the
chain of layers reaches them. Copies 5 to 7 are inside the checker and
their owners sit in crates every reader is above. Copy 8 is inside the
count. None of these five exists for want of reach.

The index itself is well placed as a door: 30 readers ask it and no
reader reads the log for spent or live on its own. What is wrong is
the side of the line it stands on.

## What I did not get to

- I read 8 of the 77 pairs inside the checker. The rest are counted
  only. The 3 field mirrors inside the checker (`Reached` and `Held`,
  `Turned` and `Progressed`, `records::Written` and `FieldAddress`) were
  not read past their fields.
- Whether `has_cell` of the checker and of typing hold one fact.
- No program shows any copy disagreeing today. For copy 4 the program to
  write is an unknown of a type of one value that is no proposition, in
  an argument of a request.
- The count of ways up is an upper bound. The fact base has no return
  types, so I could not keep only the functions that can give a wait.
- Copies inside the rules where no a2 row points: the three families of
  a known former (`fractional_family`, `divisible_family`,
  `shelled_family`, in `duplicates.md`) still stand. I did not judge
  them.
- Literature I read and used: Matita (CADE 2011, the system paper, all
  6 pages) and Build Systems à la Carte (§4.2). Not read: Andromeda's
  nucleus, Salsa's durability and red-green marking, Adapton,
  elaborator reflection and proof-carrying code. None of what I write
  rests on them.
