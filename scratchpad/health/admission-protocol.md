# What the rules take on their driver's word about a block

The checker drives the rules from the first statement of a file to the
block admitted, and no second pass reads the finished block. So what the
rules do not check for themselves of what the driver states about a
declaration, a member and a block, they believe. This file lists every
way the checker and the command reach that ground, the obligation each
puts on its caller, and what happened when the obligation was broken on
purpose. It is the second file of its kind, after `count-protocol.md`,
and does not repeat its rows.

## How it was done

Each breach was planted with the smallest edit, on
`refactor/no-second-pass` at `93ff25626`, in the one profile `cargo
build` makes (debug assertions on), and taken back with `git checkout`
before the next. The programs that reach the edited path were checked
with `luminus check --root std=library`, a folder of `tests/` with its
folders as roots, and the answers compared with the same programs on the
clean tree, built again after each planting was taken back. Where the path needs a build (`//~ BUILD`) or the
base of the library, the runner was used: `cargo test -p luminus_cli
--test programs -- <program>`. Where a planting accepted a program the
text refuses, the smallest such program was written; each is below, and
each is refused on the clean tree with the code given. One planting (row
38, admission whatever was said) was also run over the 631 programs of
`tests/` with a line that names each block admitted after an error.

The outcomes are those of `count-protocol.md`:

- **compile**: a type refuses the edit;
- **lint**: the structure test or `clippy -D warnings` refuses it;
- **every build**: the rules refuse it in every build (a `Wrong`, said as
  LUS9003 or LUS7001, or in the checker's words where the rule's
  refusal has some; an `assert!`; or a panic), so the mistake is a fault
  of the compiler and never an acceptance;
- **debug**: only a `debug_assert!` or a test sees it;
- **nothing**: nothing names the mistake. Then one of: *accepted* (a
  program the text refuses passes), *told otherwise* (the program is
  refused with another error, or a valid one is refused), *no change*
  (every program reached is told what it was told), *not reached* (no
  program found reaches the edited path with a value that matters).

The structure test and `clippy` were not run on each planting; the
warnings of the build were read. Where a spelling left a name unused
(rows 20, 27), that is its spelling, not the breach. A refusal dropped
is spelled as a way of `Reading`, a refusal read as none
(`refused_as_none()?`), which `clippy.toml` and `DROPPED_ERRORS` allow:
so the plantings of rows 25 and 36 are written, and they build with no
warning.

## What refuses each row now

The ten changes of "What nothing refuses, ranked" are made on
`refactor/no-second-pass`. Each planting below was planted again on the
tip of its change, refused as said, and taken back; the programs of "The
programs accepted" are refused on that tip with their codes, and the two
programs of "On the clean tree" are refused there, each with a program
of `tests/`.

| Row | What refuses it now | Planted again |
|---|---|---|
| 27 | **every build**: `DefiningBody::answer` fits the body at the type it asked (`body_fits`), one value where the driver walked it there, else the two compared, a blocked comparison owed | `infer` for `check_against` in `definition.rs`, `body`: `body_type` is LUS2001 at its statement |
| 28 | **compile**: `Check::statement_ends` takes `&[Defined]`, the member and its body, which only `DefiningBody::answer` and `Typing::body_at_declared` make, the second fitting the body at the type its member declares; the fields are private | a `Defined` of one member with another's body, in `statement_ends`: E0616 |
| 25 | **every build**: `declared_class` keeps its first refusal on the check (`Typing::declaration_refused`), and the end of the block refuses by it (`BlockEnd::declared`) | `top_level_class` reads the refusal as none: `top_linear` is LUS7001 |
| 36 | **every build**: as 25, for `Formed::judged`, with the former | `formed.judged(..).refused_as_none()?`: `free_bag` is LUS7001 |
| 38 | **compile**: there is no choice. `Judged::give_up` is gone; `Judged::admit` takes the check's note of the errors said (`ErrorsSaid`, lent once by `Check::errors_said`, private, noted by `CheckerState::say`, the one door) and refuses where one was said, where a statement failed (`statement_fails`, which fails every member it reserved), and where a lemma states no rule | an `ErrorsSaid` of no error handed to `admit`: E0451. The door made to note nothing: `forge` is still refused, its import statement failing (LUS1005) |
| 40 | **compile**: `Check::shape_apart` takes no key. A constructor's declaration holds its name (`Declaration::Constructor`, the block's table of names), given to the rule that declares it, so the shape of a `type` nothing binds is told by its block alone (`Admissions::held_shape`) | a key emptied and handed to `shape_apart`: E0061. `shapes` is LUS2001 (`tests/inductive/shapes_by_their_names.lus`) |
| 1 | **every build**: the run reads, of the syntax of the modules of roles, the rows the roles it declares answer alone (`Roles::rows`, `Role::known_alone`), and `RowsInForce::member` refuses one of them that no member given answers (`Unanswered`, said LUS1004, `library.md`, Roles) | the rows of the modules of roles below given as none: `memory/no_layout.lus` is eleven LUS1004, `memory/array_count.lus` six |
| 10 | **compile**: `operation_on_values_fits` is the rules' own (private); what the declaration of an `external` states is made only by `Check::external_stated` (`ExternalStated`, private), from what its attributes write (`ExternalWritten`), read against its type | `on_values` stated of an external whose type fits, in `stated_of_external`: E0624. Stated of every external: the library's are LUS9003, the rules refusing each whose type does not fit |
| 11 | **compile**: as 10; the rules map the binders `polarity` names to the former's binders of a sort (`former_binders`) | a polarity `contained` where no attribute writes one, made in `stated_of_external`: E0451 |
| 32 | **compile**: `declare_former` takes no declared type; it reads the member's declaration, `Declared` where a forward declaration or the type the definition writes declared it (the checker declares the member at that type first) | the declared type handed in and dropped: E0061. The declaration at the written type left out: `typed` unused, refused by `clippy -D warnings` |
| 43 | **compile** at each gate: which function is `main` of a build is one question (`CheckerState::main_of_build`, `is_main_of_build`, `luminus_checker_state/src/main_of_build.rs`), whose answer alone names the value of `main` | the question left out of `starts_here`: E0425. Its root module made any file: `concurrency/main_holds.lus` with no `//~ BUILD` passes; the checker's by design (`compiler/architecture.md`, Modules) |
| 20 | **nothing**: one place, `definition.rs`, `defining`, which every statement that defines a member passes, in place of four | the call left out: the definition unfolds where the text says it does not, which is sound; `computation/unfolds_only_when_closed.lus` fails its marks |

On the clean tree, the two programs of the next section:

- the definition that stands over a lemma that states no rule is
  LUS2051 at the lemma, said in the run with a note at `mine`
  (`tests/modules/over_no_rule`): the admission of the block of
  `no_call` asks `rule_stands`, and `uses` is not admitted over it;
- a definition of a `std` written before `layout` reads the row of
  `layout`, which no member answers yet and a role of the run does: it
  is LUS1004 (`tests/modules/layout_after_its_use`, which writes one
  after `layout` too, LUS6002). The prelude now declares `Bool`,
  `Natural`, `Scalar`, `Layout` and `layout` before its first
  definition that runs, and every program of `tests/` and `library/`
  is told what it was; the program of the next section, in a copy of
  the library, is LUS6002 at `by_value` and at `mine`.

Where the structure differs from the ranked proposal: the note of the
errors said is a value the check lends its driver's state, not a mark
on the rules' check, since the one door is `CheckerState::say`, which
holds no check; the lemmas are asked inside `Admissions::admit_block`
with the place of each block they read as data (`Lemmas`), which no
closure carries; a polarity stays an attribute of the language, and the
rules read what it writes against the declared type, where the proposal
made it a mark of the binder, a change of `language/` and of the terms;
and which function is `main` is a value whose maker is in another crate
than its gates.

## On the clean tree

Two programs the text refuses pass on the clean tree.

**A definition stands over a lemma that states no rule.** A run that
reaches a lemma through a root, through a second module, says nothing of
it (exit 0). `language/errors.md`, What a run reports: "A definition that
stood rests on no failure, since a definition stands only over
definitions that stood." `no_call` does not stand (LUS2051), `uses`
stands over it, and `mine` rests on `uses`.

```
// lib/a.lus
public no_call = function (n: Natural) -> Computes(n, n) {
    .Reflexivity
};

// lib/b.lus
(no_call) = lib.a;
public uses = function (n: Natural) -> Natural { proof = no_call(n); n };

// main.lus, checked with --root lib=lib
(uses) = lib.b;
mine = function (n: Natural) -> Natural { uses(n) };
```

Why: `rule_stands` is asked by the checker after the block is admitted
(`luminus_checker/src/definition.rs`, `check_block`, the loop over
`Rule::is_stated`). The block of `no_call` is in the set of admitted
blocks by then, and only the checker marks it failed (`whole = false`,
`Standing::Failed`). The admission of `uses` asks only that each import
is in that set, so it stands, and the walk of what a run reports starts
from the blocks that failed (`luminus_cli/src/check.rs`,
`reached_failures`). Named directly, `(no_call) = lib.a` in `main.lus`,
the error is said through the name's alias. The lemma is a proof, so no
false program runs; what breaks is the rule of what stands.

**The prelude's definitions before `layout` are walked with no layout.**
Only a file under `std` reaches this. In a copy of `library/` with these
two lines after `Byte` (`prelude.lus`, line 2599):

```
public Chain2 = type { End, Link(value: Byte, rest: Self) };
public by_value = function (c: Chain2) -> Chain2 { c };
```

the program

```
also = by_value;
mine = function (c: Chain2) -> Chain2 { c };
```

is refused LUS6002 at `mine` alone: `by_value`, the same function, stands.
A block reads `layout` by its row (`Stating::Layout`), and the rows of a
file are those of its blocks before (`luminus_names`, `Names::rows`).
`layout` is declared at line 2636, so for every block of the prelude
before it no row answers, the rules read that as "the run has no
`layout`" (`luminus_conversion/src/layout.rs`, `layout_member`), and the
copies a block demands are walked with no layout asked
(`luminus_rules/src/copies.rs`, `copies_demanded`). Row 1 is the same
reading reached by a driver.

## The entry points

What the checker crates and the command reach of this ground: what is
public on `Check` and its layers for a declaration, a member and a
block, what `luminus_rules` re-exports for admission, and the checker's
and the command's own statements about the source that the rules then
take. 38 entry points.

The rules (`luminus_rules/src/declaring.rs`, `ends.rs`, `admitted.rs`;
`luminus_typing/src/declarations.rs`, `main_type.rs`):

1. `Check::new` and what it is given: the rules of computation in force
   and the rows (`InForceForBlock`), who finds the ranks, the limits
2. `Check::name`
3. `Check::reserve_member`
4. `Check::import`
5. `Check::statement_starts`
6. `Check::declare`
7. `Check::declare_external`, with `operation_on_values_fits`
8. `Check::failed`
9. `Check::state_acts`
10. `Check::close_cycle`
11. `Check::state_budget`, `Check::within`
12. `Check::state_only_when_closed`
13. `Check::state_log`
14. `Check::state_known`
15. `Check::declare_entry`
16. `Typing::declared_type` and `DeclaringType::answer`
17. `Typing::declared_class`
18. `Typing::class_declared`
19. `Typing::definition_body`, `body_of` and `DefiningBody::answer`
20. `Typing::declares_types`
21. `Typing::declare_former`, then `Forming::declare_constructor`,
    `Forming::ends`, `Formed::judged`
22. `Check::statement_ends` and the `StatementEnded` it gives
23. `Check::statement_fails`
24. `Check::block_ends`, then `Judged::end`, `admit` or `give_up`, and
    `BlockEnd`, `Frozen`, `Shown`, `Admitted`
25. `Check::shape_apart`
26. `Admissions` (`new`, `over`, `beside`, `finish`, `beneath`,
    `limits`) and `AdmittedBlocks`
27. `Typing::main_fits` and `left_in_main`

The checker's statements of the source (`luminus_checker_state`,
`luminus_checker`, `luminus_names`):

28. the attributes (`attributes.rs`, `read`, `placed`, `carried`), which
    give 7, 11 to 14 and 21 their values
29. the table of instances (`definition.rs`, `state_instance`)
30. the roles (`definition.rs`, `state_role`, `laid_out_former`;
    `roles.rs`, `rows_told`)
31. visibility (`Module::field`, `CheckerState::may_write`)
32. the key of a shape (`definition.rs`, `shape_key`)

The command (`luminus_cli/src/check.rs`, `sources.rs`, `target.rs`):

33. the roots and the sources
34. the order of the files (`parallel.rs`, `in_order`)
35. the base (`Base::taken`)
36. a build: its root module and `main`
37. the target
38. what a run reports (`reached_failures`, `CheckedBlock::stands`)

What the builder states (`luminus_terms/src/builder.rs`) is reached only
through these. Each statement of the builder, and the rule that writes
it:

| Builder | Written by | Who may call it |
|---|---|---|
| `declare_ahead` | `Typing::write_declared` | `Check::declare` (6) |
| `define`, `define_static_cell`, `rewrite_body` | `Typing::write_defined`, which reads the declaration and whether the body is a call of the static cell | `Check::statement_ends` (22) |
| `external_held` | `Typing::write_external` | `Check::declare_external` (7) |
| `external`, `assume` | `Writer::fail` | `Check::failed` (8), `statement_fails` (23) |
| `former`, `constructor` | `Typing::write_former`, `write_constructor` | `declare_former`, `Forming::declare_constructor` (21) |
| `state_gives_proof` | `ends.rs`, `statement_closes`, from the class of the type | the rules alone: derived |
| `state_rule` | `Writer::state_read`, from the row asked | the rules alone: derived |
| `set_acts` | `Writer::set_acts` | `Check::state_acts` (9) |
| `close_cycle` | `Writer::close_cycle` | `Check::close_cycle` (10) |
| `state_budget`, `state_only_when_closed`, `state_log`, `state_known` | the `Writer` methods of the same names | 11, 12, 13, 14 |

The `Writer` is lent to a driver by a shared reference only
(`Check::writer`); its mutable form is `WorkForRules::work_mut`, which
`luminus_rules` does not re-export.

## The rows

One row for each obligation: 52 rows over the 38 entry points. 42 rows
were tried, 41 by a planting and one by a program alone (row 6); 10 were
not, each with why (the last section). Of the 42: compile 3, lint 0,
every build 14, debug 0, nothing 25. Of the 25: 14 accepted a program
the text refuses, 6 told the program otherwise, 3 changed nothing that
was said, and 2 were not reached.

The five grounds of the task, by row: what a declaration is said to be,
rows 5 to 36; the attributes and the roles, rows 10, 11, 20 to 23, 34,
44 and 45; the order of things, rows 13, 18, 29, 35, 37 and 48, with
`count-protocol.md` rows 43 and 45; what crosses between blocks, rows 1
to 3, 6, 38 to 42, 46 and 49, and the cache in the last section; what
the command states, rows 43 and 47 to 52.

Paths below are under `compiler/crates/`.

| # | Entry | What the driver must do | Stated where | The planting | What happened |
|---|---|---|---|---|---|
| 1 | 1 | Give a check the rows of the modules of roles below its file | `luminus_work/src/stated.rs` ("trusted for which member answers a row, and that none does") | `luminus_names/src/names.rs`, `rows_in_force`: `RowsInForce::new(&self.rows, program.rows(), &[])` | **nothing, accepted**: `memory/no_layout.lus` passes with its six LUS6002 gone, and `memory/array_count.lus`. No row answers `layout`, so no layout is asked; the admission compares what the block states with the same rows |
| 2 | 1 | Give a check the rules of computation in force where its block is written | `luminus_work/src/rules_in_force.rs`; `Names::rules_in_force` | `rules_in_force` gives `InForce::default()` | **nothing, told otherwise**: valid programs refused: `computation/list_pattern.lus` 1 LUS2001 becomes 4, `modules/rules` two more LUS2001 |
| 3 | 1 | Hand in who finds the ranks of levels, trusted for nothing | `luminus_levels/src/facts.rs`, `Ranks` | a `Ranks` written in `luminus_checker` that answers yes to every fact and gives no rank | **compile**: E0277, `Ranks` is sealed (`sealed::Sealed`) |
| 5 | 3 | Declare every member reserved | `declaring.rs`, `reserve_member` | `definition.rs`, `reserve`: a second member reserved and left | **every build**: LUS9003 "the checker left a block it cannot freeze" (`FreezeError`) |
| 6 | 4 | Import only members of blocks that stood | `declaring.rs`, `import` | none: a program does it, `modules/failed_reached`, and three files: `a` declares `public wrong: u64 = Flag.Up`, `b` defines `through` over `wrong`, `main` calls `through` | **every build**: the admission refuses the block of `b` (`NotAdmitted`), which is said nowhere since the error it rests on is said (`admission_refused`) |
| 8 | 6 | Declare a member once | `declaring.rs`, `is_type_of_member` | `definition.rs`, `definition_of`: `declare` called twice | **every build**: LUS9003, malformed at `declaring.rs:145` |
| 10 | 7, 28 | State a machine operation on values only where `#[operation_on_values]` is written | `attributes.rs`, `placed`; `declaring.rs`, `declare_external` checks only that the type fits | `placed`: `on_values` true for every external of a function that runs whose type fits | **nothing, accepted**: `region_c` below |
| 11 | 7, 28 | State of a declared former the polarities its `#[polarity]` writes, mixed elsewhere | `attributes.rs`, `placed`; `Declaration::External` | `placed`: each binder of a sort stated `Contained` where no attribute is written | **nothing, accepted**: `polarity` below. Stated `Positive`: no change, LUS5004 |
| 13 | 8 | Fail a member declared ahead whose definition failed | `definition.rs`, `define_ahead`'s caller; `Writer::fail` | the call `check.rules.failed(member)` removed; and `undefined` left with no member | **every build**: LUS9003 "the checker left a block it cannot freeze": a member declared and never defined does not freeze (`FreezeError::Undefined`). Both plantings |
| 14 | 8 | Fail no member that stood | `declaring.rs`, `failed` | `definition.rs`, `definition`: `failed(reserved)` for every member outside the library | **every build**: LUS9003, malformed at `ends.rs:321`: `statement_ends` refuses the body of a member now assumed |
| 15 | 9 | State whether each definition is an action, at its rank | `declaring.rs`, `state_acts`; `ends.rs`, `stated_action` | `actions.rs`, `settle`: `Acts::No` for every definition; then no `state_acts` at all (both sites) | **every build**: LUS7001 in each program of `actions/`, both plantings. A definition stated nothing is read as no action |
| 16 | 10 | State the list each definition of a cycle goes down by | `termination.rs`, `stated_termination` | `luminus_checker_state/src/termination.rs`: `&list[..0]` | **every build**: LUS7001 (`Recursion`) in every program of `termination/` checked |
| 17 | 10 | State where each definition holds what may not end | `ends.rs`, `stated_holds` | the holds of each cycle stated empty | **every build**: `holds` below is LUS7001 (`MayNotEnd`) in place of LUS5003 |
| 18 | 10 | Close every cycle, once its bodies are written | `ends.rs`, `stated_termination` (`Position`); `builder.rs`, `close_cycle` | `writer.close_cycle(&cycle)` removed | **every build**: LUS7001 (`Position`) for every definition. A cycle closed before its bodies is an `assert!` (row 29 met it) |
| 19 | 11 | State `budget(n)` on what the statement defines | `declaring.rs`, `state_budget` | `definition.rs`, `state_budget`: the call removed | **nothing, no change**: `elaboration/budgets.lus`, `equality/deep_rows.lus`. No rule reads the budget a block states (`Read::budget` has no caller); the checker spends `n` itself (`within`) |
| 20 | 12, 28 | State `#[unfolds_only_when_closed]` on the member it stands before | `declaring.rs`, `state_only_when_closed` | the four calls in `definition.rs` removed | **nothing, accepted**: `computation/unfolds_only_when_closed.lus` and `arithmetic/unfolds_only_when_closed.lus` pass with their three errors gone. Sound: the definition unfolds where the text says it does not |
| 21 | 13 | State each log a former declares | `declaring.rs`, `state_log` ("no statement a rule reads") | `logs_declared.rs`: the call removed | **nothing, told otherwise**: `loops/trace.lus` two LUS2002 more, `meetings/log.lus` four more |
| 22 | 14 | State a known name of the member that has its shape | `declaring.rs`, `state_known`; `known.rs`, `stated_known` | `definition.rs`, `laid_out_former`: `Byte` stated a former of the table of addresses | **every build**: `state_known` refuses the shape at once (`KnownShape`: `Address` asks one binder of a sort), `Byte` is stated none and its declaration fails. `f = function (b: Byte) -> Byte { b };` is told LUS1015 at `prelude.lus:2598` and LUS1004 at `bytes.lus:38`, where the clean tree accepts it |
| 23 | 14, 29 | State an instance at the former of its slot | `known.rs`, `known_holds`, `Known::Instance` | `state_instance`: the former named is the trait | **nothing, told otherwise**: the rules refuse the shape and the instance is stated none; `tokens/a_request_waits.lus` two LUS4019 more, `tokens/looks.lus` a LUS4025 more |
| 25 | 17 | Ask `declared_class` of every declaration, and fail it where it refuses | `declarations.rs`, `declared_class`: its refusal goes to the driver alone | `definition.rs`, `top_level_class`: the refusal read as none (`refused_as_none()?`) and the member taken as a value | **nothing, accepted**: `top_linear` below; `memory/declared.lus` passes |
| 26 | 18 | Propose a `type` with a declared type at the class its sort writes | `declarations.rs`, `class_declared` | `definition.rs`, `type_definition`: `Free` proposed | **nothing, told otherwise**: valid `Purse: Type = type { (c: Coin) }` is LUS2018 and `Proof: ghost Type = type { (n: u64) }` LUS2019; `inductive/declared_types.lus` gets eight errors |
| 27 | 19 | Walk a body at the type `body_of` asks | `declarations.rs`, `DefiningBody::answer` gives back the part as it came; `asked_at` checks only its attempt | `definition.rs`, `body`: `infer(check, value)` for `check_against(check, value, expected)` | **nothing, accepted**: `body_type` below. Spelled so, `check_against` is an unused import, a warning of its spelling |
| 28 | 22 | Give each body under the member it was walked for | `ends.rs`, `statement_ends`, which checks only that the member is the statement's own | `definition.rs`, `statement_ends`: the bodies of the first two members swapped, outside the library | **nothing, no change**, but the block admitted is wrong: `pair: (step: function (x: u64) -> Flag, count: u64) = (step = ..., count = 3)` passes, and `dump core` shows `pair` defined as the function and the field's member as the tuple. In the library the same swap fails programs downstream (told otherwise) |
| 29 | 22 | End in the rules each statement that stood | `ends.rs`, `statement_ends` | `StatementEnded` (public fields) made by the checker in place of the call | **every build**: the `assert!` at `luminus_terms/src/builder.rs:568`, "a cycle that is closed holds definitions with their bodies", as the checker closes the cycle of a body never written |
| 32 | 21 | Give `declare_former` the type the `type`'s forward declaration states | `declarations.rs`, `declare_former` (`declared: Option<Value>`) | `definition.rs`: `declared_at.map(..).filter(\|_\| false)` | **nothing, accepted**: `valued` below. `inductive/declared_type_errors.lus` keeps one LUS2001 of five |
| 33 | 21 | State how many binders of a `type` are parameters | `definition.rs`, `stated_parameters`; the rule of a constructor | all binders stated parameters; then none | **every build** where more are stated: LUS9003 (the constructor's rule) in `inductive/indices.lus`, `index_problems.lus`, and the library's roles refused. Where fewer: **told otherwise**, valid programs refused (`inductive/positivity.lus`) |
| 34 | 21, 28 | Refuse a `tag(W)` whose `W` does not hold the last constructor | `definition.rs`, `type_definition` | the check made unreachable | **nothing, told otherwise**: a `tag(u8)` type of 300 constructors loses its LUS1015 and keeps LUS6002 where code gives one: the layout refuses it |
| 35 | 21 | End a `type`'s constructors before its statement ends | `ends.rs`, `statement_ends` (`former_whole_all`) | `definition.rs`: return before `forming.ends` | **every build**: LUS9003, malformed at `ends.rs:311`, at every `type` |
| 36 | 21 | Fail a `type` where `Formed::judged` refuses its stated class or proposition | `declarations.rs`, `former_ends`: a final refusal goes to the driver alone | `definition.rs`, `type_definition`: `formed.judged(..).refused_as_none()?; Ok(())` | **nothing, accepted**: `free_bag` below; `propositions/rule_four_errors.lus` loses its LUS2047 |
| 37 | 24 | Take the end of a block once, then admit it or give it up once | `ends.rs`, `block_ends(self)`, `admit(self)`, `give_up(self)` | `block_ends` called twice; `admit` then `give_up` | **compile**: E0382 both |
| 38 | 24 | Give up a block where an error was said | `definition.rs`, `check_block` (`given_up`); `ends.rs`, `Judged::give_up` ("whoever writes it said an error about it") | `given_up` false wherever an error was said | **nothing, accepted**: `forge` below. With `admit` alone and `whole` kept, the rules admit a block that said an error in 29 programs of `tests/` (below) |
| 39 | 24 | Have an `Admitted` only from the rules | `admitted.rs`, `Admitted` | `Admitted { block }` written in `definition.rs` | **compile**: E0451, the field is private |
| 40 | 25, 32 | Key a shape by the names and the publicity of its constructors | `ends.rs`, `shape_apart` (`extra`, "compared and never read") | `local.rs`, `shaped`: the key emptied | **nothing, accepted**: `shapes` below |
| 41 | 25 | Set apart a `type` with all its constructors | `local.rs`, `shaped` | the last constructor left out of the group, outside the library | **nothing, no change**: the `type` is not set apart and stays a member of its block (`dump core`); `type { A, B }` with `.B` given passes, and a `match` with no `.B` is LUS2014, as on the clean tree |
| 43 | 27, 36 | Enter under the first thread, and let leave what `main` may leave, only the body of `main` of the root module of a build | `main_type.rs`: the rules let any function of `main`'s type that is the whole value of a definition (`binders.rs`, `main_entered`); `root_module.rs` gates by name and module | the gate of `root_module` removed from `starts_here`; then from `is_main_function` too | one gate: **no change** (LUS4018). Both: **nothing, accepted**: `tests/concurrency/main_holds.lus` with no `//~ BUILD` passes; clean LUS4018 |
| 44 | 29 | Put an instance in the table only from the module of its trait or of its former | `definition.rs`, `state_instance` | the check made unreachable | **nothing, accepted**: `coherence` below |
| 45 | 30 | Tell the role each row asked rests on | `roles.rs`, `rows_told` | the loop over the rows emptied | **nothing, not reached**: `modules/failed_role`, `failed_rule`, `role_order` are told what they were told |
| 46 | 31 | Find a name of another module only where it is `public` | `luminus_names/src/names.rs`, `Module::field` | `named.public \|\| !named.public` | **nothing, accepted**: `forge` below, and `modules/visibility` loses four of its LUS1005 (a constructor still goes through `may_write`). By design: the rules know no module |
| 48 | 34 | Check a file after the files it reaches | `check.rs`, `run` (`waits_on`) | `in_order` given no waits | **every build**: a panic, "a file is checked after those it reaches", then a poisoned lock (`parallel.rs:324`); exit 101 |
| 49 | 35 | Take a module from the base only where its text and its paths are the same | `check.rs`, `Base::taken` | `same` ignored | **nothing, told otherwise**, in the runner alone (the command keeps no base): `modules/failed_role`'s own prelude is taken as the base's, its LUS2001 is lost and LUS1004 said |
| 50 | 36 | Refuse a root module of a build with no `main` | `check.rs`, `check_file` (LUS6005) | `&& false` | **nothing, accepted**: `elaboration/main_none.lus`, "marked ERROR LUS6005, and it is not reported" |
| 52 | 38 | Report what a failed block rests on | `check.rs`, `reached_failures`; `definition.rs`, `whole` | `whole` kept where the admission refused for an import not admitted | **nothing, not reached**: `modules/failed_reached`, `failed_beside` and the three files of row 6 are told what they were told. On the clean tree the first program of this file is accepted |

The rows not tried (4, 7, 9, 12, 24, 30, 31, 42, 47, 51) are in the last
section.

### The programs accepted

Each passes with exit 0 under its planting, and is refused on the clean
tree with the code given.

Row 27, a body not walked at its type (LUS2001):

```
Flag = free type { Up, Down };
x: u64 = Flag.Up;
```

Row 36, the refusal of a `type`'s class dropped (LUS2018):

```
Coin = linear type { (n: u64) };
Bag = free type { (c: Coin) };
twice = function (bag: Bag) -> (first: Bag, second: Bag) { (first = bag, second = bag) };
```

Row 25, the refusal of a declaration's class dropped (LUS2031):

```
Coin = linear type { (n: u64) };
external coin: Coin;
twice = function () -> (first: Coin, second: Coin) { (first = coin, second = coin) };
```

Row 38, a block that said an error admitted (LUS1005); and row 46, the
same program with visibility gone:

```
// app/key.lus
public Secret = type { (value: u64) };
public seal = function (value: u64) -> Secret { .(value = value) };
open = function (secret: Secret) -> u64 { secret.value };

// app/forge.lus
(Secret, open) = app.key;
public peek = function (secret: Secret) -> u64 { open(secret) };

// main.lus, checked with --root app=app
(peek) = app.forge;
(Secret, seal) = app.key;
seen = function () -> u64 { peek(secret = seal(value = 7)) };
```

Row 11, a polarity no attribute writes (LUS5004):

```
external Wrap: function (T: Type) -> free Type;
Bad = type { Make(f: Wrap(Self)) };
```

Row 40, the key of a shape emptied (LUS2001):

```
swap = function (x: type { Up, Down }) -> type { Down, Up } { x };
```

Row 10, a C function stated an operation on values (LUS4024):

```
(Name) = std.logical;
(Invariant, Mask, ThreadId, Stake, open, close) = std.invariant;
external scaled_in_c: function (a: u64) -> u64;
twice = function (
    name: Name,
    P: tracked Type,
    thread: ThreadId,
    handle: Invariant(name, P, .Atomic, 1),
    objective: Objective(P),
    stake: Stake(name, 1),
    mask: Mask(thread, .Top),
    a: u64,
) -> (stake: Stake(name, 1), mask: Mask(thread, .Top), x: u64) {
    (inside, opened) = open(handle = handle);
    y = scaled_in_c(a = a);
    close(handle = handle, opened = opened, inside = inside);
    (stake = _, mask = _, x = y)
};
```

Row 32, a `type` declared ahead at a type that is no type of it
(LUS2001):

```
Valued: function (T: Type) -> u64 = type (T: Type) { (value: T) };
```

Row 44, an instance in a third module (LUS1015):

```
// app/t.lus
public Size = type (T: Type) { public (size: function (x: T) -> u64) };
// app/f.lus
public Coin = free type { public (n: u64) };
// app/x.lus
(Size) = app.t;
(Coin) = app.f;
#[instance]
public coin_size: Size(Coin) = .(size = function (x: Coin) -> u64 { 1 });
// main.lus
(coin_size) = app.x;
```

Row 17 is refused under its planting, LUS7001 in place of the clean
tree's LUS5003; its program, for the record:

```
(ThreadId) = std.invariant;
(Obligations) = std.threads;
Spin: Type = function (n: u64, thread: ThreadId = _, obligations: Obligations(thread, .Nil) = _) -> u64;
spins = function (n: u64, thread: ThreadId = _, obligations: Obligations(thread, .Nil) = _) -> u64 {
    loop forever unbounded { forever() }
};
take = function (g: ghost Spin, x: u64) -> u64 { x };
direct = function (x: u64) -> u64 {
    take(g = spins, x)
};
```

Rows 1, 20, 43 and 50 accept programs of `tests/`, named in their rows.

### The blocks the rules admit after an error

Planted with `admit` in place of `give_up`, and with the checker's own
mark (`whole`) kept, the rules admit a block that said an error in 29
programs of `tests/`. Nothing changes in what is said, since the
checker still marks each failed; but each is a block the rules alone
would let stand. The codes said in those blocks, and where:

| Code | Programs |
|---|---|
| LUS1015, an attribute that does not fit | `concurrency/operation_on_values`, `memory/layouts`, `judgments/no_mask`, `objective_errors`, `inductive/tags_that_do_not_fit`, `elaboration/attribute_log`, `attributes`, `attribute_role`, `attributes_ahead` |
| LUS1014, an attribute that is none | `memory/layouts`, `elaboration/attributes` |
| LUS2011, no such field | `concurrency/operation_on_values`, `modules/role_order`, `role_shape`, `visibility` |
| LUS1005, not `public` | `modules/forward`, `visibility` |
| LUS1007, defined twice | `modules/values`, `elaboration/errors` |
| LUS0005, a statement out of its place | `modules/values`, `inductive/unbound` |
| LUS1004, an unknown name | `inductive/labels` |
| LUS2008, LUS2037, the binders of a `type` | `inductive/index_errors` |
| LUS6010, LUS6013, LUS6015, what crosses to C | `externals/c_crossing`, `variadic`, `vectors` |
| LUS2031, LUS2017, LUS2018, a declaration's class | `memory/declared`, `usage/declarations`, `class_errors`, `constants/keys_errors` |
| LUS2018, LUS2047, a `type`'s class or proposition | `inductive/free_type_used_once`, `declared_type_errors`, `propositions/rule_four_errors` |
| LUS2001, a former at its declared type | `inductive/declared_type_errors` |
| none said: a definition not checked | `modules/roles` |

Three causes: a rule of the source the rules cannot read (visibility,
attributes, names, roles, where a statement stands); a refusal a rule
gives its driver and keeps nowhere (`declared_class`, `Formed::judged`,
the crossing to C); and `statement_fails`, which fails only the members
a failed statement left with no declaration or one declared ahead
(`ends.rs`, `left`), so a `type` or an `external` its statement wrote
before the error stands.

## The fixes

The five fixes the task names, the rows of their mistakes, and what
refuses the same mistake today.

| Fix | Rows | What it fixed | What refuses it today |
|---|---|---|---|
| `892fdf5b3` (197) | 3 | Admission read the level table the block arrived with | The table is written at admission from what the check kept (`LevelsKept::state`), and who finds the ranks is sealed: one written by the checker does not compile (row 3) |
| `ff4896c01` (222) | 1, 45 | A role's member read only where the block stated it; an absent read meant "none" | A block that states otherwise than a row it asked is refused (`Stated::as_read`, `NotStatedAsRead`). But the rows are the driver's, and "no row answers" is still read as "the run has none": a driver that gives fewer rows is believed (row 1, accepted), and the prelude before `layout` is so on the clean tree |
| `6fe038a2d` (131) | 38, 52 | A block that said an error was admitted with its definitions assumed | One line of the checker, `given_up` in `check_block`: planted, it accepts (row 38). The rules admit 29 such blocks of `tests/`. The same mistake reaches acceptance on the clean tree through `rule_stands`, asked after admission (the first program of this file) |
| `ddeae399c` (371) | 35, 37 | A probe and its end were two calls a driver had to pair | Probes are not this ground. The pairs here: the end of a block, then one of admit and give up, are consuming methods (row 37, compile); a `type`'s constructors and its end are steps of one rule, and a statement that ends with one open is malformed (row 35, every build). The refusal the last step gives is the driver's to act on (row 36, accepted) |
| `8eaaf19a8` (381) | 16, 21, 27 | A step outlived its attempt | The steps of a declaration (`DeclaringType`, `DefiningBody`, `Forming`, `Formed`) are each an `InAttempt`, refused where the attempt was given up. Not planted here: `count-protocol.md` row 8 showed the same `alive` |

## What nothing refuses, ranked

First the rows that accept a program the text refuses, the most a breach
loses first; then those that only change what is said or change
nothing. For each, the smallest change of structure that makes the
breach impossible to write, and the call sites it touches, counted on
`93ff25626`.

1. **Rows 27 and 28: a body is believed to be of its member's type.**
   `DefiningBody::answer` gives back the part it is handed, and
   `statement_ends` writes any `Typed` as the body of any member the
   statement owns: one call left out admits any ill-typed definition, and
   a body given under another member admits a wrong block with nothing
   said. Change: `DefiningBody::answer` fits the part at the `Expected`
   it made itself, as every rule that asks a part does
   (`Check::checked`), and gives a `Defined`, member and body, which only
   it makes; `statement_ends` takes `&[Defined]`. Touches the 7 sites
   that hand a body (`definition.rs:2097`, `:2215`, `:2244`;
   `local.rs:384`; `expression.rs:1189`; `measure.rs:1570`, `:1798`), of
   which 2 go through `body_of` today; the members lifted
   (`local.rs`, `expression.rs`) and the fuelled definitions
   (`measure.rs`) are declared, then their bodies asked through it.
2. **Rows 25 and 36: a refusal of a declaration goes to the driver
   alone.** `declared_class` and `Formed::judged` refuse to their
   driver, the check keeps nothing, and `statement_fails` leaves a
   `type` or an `external` its statement wrote. Change: both keep their
   first refusal on the check, as the count's is kept
   (`Ended::counted`), and `BlockEnd::refused` refuses the block;
   `statement_fails` fails every member reserved since the statement
   began, whatever its declaration. Touches the rules
   (`declarations.rs`, `declared_class`, `former_ends`; `ends.rs`,
   `Ended`, `statement_fails`, `BlockEnd::refused`) and 0 call sites:
   the 3 that read the refusals (`definition.rs:2263`, `:2570`,
   `:2869`) still word them. This closes the second and third causes of
   the 29 programs above.
3. **Row 38, and the first program of this file: a block stands where
   the checker said nothing that kept it.** Which blocks are given up is
   one boolean of `check_block`, and `rule_stands` is asked after the
   block is in the set of admitted blocks. Changes: (a) every error the
   checker says passes one door already (`CheckerState::say`, which
   `error_found_by` and `say_all` call); that door notes an error on the
   rules' check too, and `BlockEnd::refused` refuses a block where one
   was noted, so `give_up` is `admit` refusing and the choice goes. What
   an attempt takes back of what was said (`take_said_since`, the logs)
   it takes back of the note. Touches 1 function, `say`, the choice
   (`definition.rs:265`), and the 6 errors `check_block` pushes past the
   door after the walk (`definition.rs:321` to `:446`): four follow a
   refusal or a freeze that failed, and the two of a lemma that states
   no rule go with (b). (b) `rule_stands` is asked inside
   `Admissions::admit_block`, given the rules in force and the
   precedence as data, so a block whose lemma states no rule is never in
   the set. Touches 1 site, the loop of `check_block`. (a) still rests on
   the checker saying the error; it makes the rule one place in place of
   one line.
4. **Row 11: a polarity no attribute writes.** A declared former's
   polarities are what the checker says the attribute wrote, and a
   binder stated `contained` lets a `type` hold itself through it, which
   proves `Empty`. Change: the polarity is a mark of the binder in the
   declared type (`contained T: Type`), read off the term the rules
   typed by `declare_external`, so the checker states none apart.
   Touches `attributes.rs`, `placed`, `declare_external`, and the 1
   attribute of `library/` (`trade.lus`).
5. **Row 40: the key of a shape is the proposer's.** Two `type`s whose
   constructors differ only by their names become one block, and `.Up`
   of one is `.Down` of the other. Change: `shape_apart` reads the names
   of the constructors from the group frozen (its table of names) and
   takes only whether each is `public`, which is visibility, the
   checker's. Touches 1 site (`local.rs:448`) and `shape_key_of`.
6. **Row 1, and the prelude before `layout`: "no row answers" is "the
   run has none".** Change: a row whose role the run declares
   (`Program`, which knows every declaration of a role from the syntax,
   `Sources::roles`) and that no row given answers is refused
   (`NoRule`), not read as none; the runtime definitions of the prelude
   before `layout` then move after it. Touches `RowsInForce::member` and
   its 1 maker (`Names::rows_in_force`).
7. **Row 10: an operation on values is the attribute's word.** The rules
   check that the type takes and gives no token; that the declaration
   is the backend's, under `std`, only the checker sees. The rules read
   no file. The smallest guard: `on_values` is read only from the
   `Attributes` that `read` makes, never computed in `placed` (1 site).
   A review refuses the rest.
8. **Row 32: the declared type of a `type` is passed in.** Change:
   `declare_former` reads it from the member's declaration, which is
   `Declared` where a forward declaration wrote one, and the argument
   goes. Touches 1 site (`definition.rs:2426`).
9. **Rows 46, 44, 43 and 50: rules of the source the rules cannot
   read.** Visibility (46), where an instance may be declared (44),
   which function is `main` of a build (43) and that a build has one
   (50) are the checker's and the command's by design
   (`compiler/architecture.md`, Modules). What makes them one place:
   `main` of a build is answered by one function that the 4 gates of
   `root_module.rs` read (lines 65, 113, 145, 205); the others are one
   lookup each already (`Module::field`, `may_write`, the `own` of
   `state_instance`, `check_file`).
10. **Row 20: `unfolds_only_when_closed`.** Sound: the definition
    unfolds more, never wrongly. It is stated at 4 sites of
    `definition.rs`; one, where the attribute is carried to the member
    defined (`attributes.rs`, `carried`), makes the call that is left
    out the only one.

The rows that only change what is said, or change nothing that was
reached:

11. **Rows 2, 21, 23, 26, 33 (fewer parameters), 34, 49.** Each refuses
    valid programs or loses an error to another: rules in force, logs, an
    instance's former, the class proposed, the parameters, the tag, the
    base. None accepts. Row 34 rests on the layout refusing where code
    runs; a `tag(W)` of no type in code is accepted, harmlessly.
12. **Rows 19, 41, 45, 52.** The budget a block states is read by no
    rule: `Read::budget` and `Writer::state_budget` can go. A group not
    whole is not set apart. Rows 45 and 52 were not reached.

## Not reached or not planted

- **Row 4 (entries 1, 11): the limits and `within`.** A limit only
  refuses, and the nets compare each program under every tuning; a
  larger budget makes no answer. Not planted.
- **Row 7 (entry 5): `statement_starts`.** `count-protocol.md` row 43:
  removed, no change on 80 programs. Not repeated.
- **Row 9 (entries 6, 16): a declared type walked outside
  `declared_type`.** `declare` asks that the part is of a sort, alive and
  under no refinement out of force (`is_type_of_member`). At the top
  level a type mentions no local, so where it is walked counts nothing.
  Not planted.
- **Row 12 (entry 7): the mark, the place of `...` and `depth`.** The
  mark is held by `declared_class` (row 25). The place of `...` is read
  by the C boundary alone, and there is no backend. `depth` names a
  binder of an `external` former, the trust boundary, and the checker
  asks `depth_binder` of it. Not planted.
- **Row 24 (entry 15): `declare_entry`.** Only `luminus_rules/tests`
  call it. A check's builder is its own (`Work::new`), every unknown of
  it gets its row from its maker, and `declare_entry` refuses one that
  has a row (`Malformed`). Not reachable with a value that matters.
- **Row 30 (entry 23): `statement_fails` for a statement that stood.**
  `count-protocol.md` row 45: the `debug_assert!` "a statement that
  fails says why", and `Failed` at admission. Not repeated.
- **Row 31 (entry 20): `declares_types`.** No driver calls it:
  `declare_former` says it itself. It only defers a question to the
  replay, so saying it early or twice decides nothing. Not planted.
- **Row 42 (entry 26): `Admissions`.** No public field; a block is kept
  by its address, which the `Arc` the set holds keeps alive; `beside`
  shares the set and `over` reads one frozen beneath. Nothing in it is
  stated by a driver. Not planted.
- **Row 47 (entry 33): the roots.** The roots are the run's word of what
  each name is, `std` among them: a run over another `std` is checked
  against it, and a `std` with no `layout` asks no layout (row 1).
  Clashes are LUS1013 (`sources.rs`). Not planted.
- **Row 51 (entry 37): the target.** The two targets are 64-bit and
  little-endian; the target is the run's choice of machine, not a fact
  about the program a rule could hold. Not planted.
- **`Check::shape_apart`'s `before` and `Judged::admit`'s `apart`.** A
  group not given is found by `expect` ("a group set apart is one of
  those given") or not set apart. Not planted.
- **`Check::keep_reads`.** `compiler/architecture.md`, Unknowns, names it
  as the one function every read of another block passes; no crate has
  it. Nothing to plant.
- **A block read from bytes, and the cache.** `luminus_terms`,
  `Block::from_bytes`, and `luminus_cache` are read by no crate of the
  compiler yet. Nothing crosses that way.
