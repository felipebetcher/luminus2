# What the rules take on their driver's word about an unknown

The checker drives the rules from an unknown made to the block ended,
and no second pass reads the finished block. So what the rules do not
check for themselves of what the driver states about an unknown and
about a term a proposer writes, they believe. This file lists every way
the checker reaches that ground, the obligation each puts on its caller,
and what happened when the obligation was broken on purpose. It is the
third file of its kind, after `count-protocol.md` and
`admission-protocol.md`, and does not repeat their rows.

## How it was done

Each breach was planted with the smallest edit, on
`refactor/no-second-pass` at `0d9ad6f81`, in the one profile `cargo
build` makes (debug assertions on), and taken back with `git checkout`
before the next. What changed was read by the suite, or by the folders
that reach the edited path: each folder of `tests/` but `syntax/`,
checked as one path (`luminus check --root std=library tests/<folder>
--format json`), each error kept as file, line and code, and compared
with the same run on the clean tree. A folder run this way checks the
files of a test of several files apart, with no roots; the comparison
holds since both sides are run so. Where a planting accepted a program
the text refuses, the smallest such program was written; each is below,
and each is refused on the clean tree with the code given. The six
(rows 41 and 42 share one) were checked again on `01b98eb6d`, the tip
after merging `origin/rules/open-items`: each is refused there as on
`0d9ad6f81`.

The outcomes are those of the two files before:

- **compile**: a type refuses the edit;
- **lint**: the structure test or `clippy -D warnings` refuses it;
- **every build**: the rules refuse it in every build (a `Wrong`, said
  as LUS9003 or LUS7001, an `assert!`, or a panic), so the mistake is a
  fault of the compiler and never an acceptance;
- **debug**: only a `debug_assert!` or a test sees it;
- **nothing**: nothing names the mistake. Then one of: *accepted* (a
  program the text refuses passes), *told otherwise* (the program is
  refused with another error, or a valid one is refused), *no change*
  (every program reached is told what it was told), *not reached* (no
  program found reaches the edited path with a value that matters).

A row is *told otherwise* where every program that lost an error gained
another in the same file; where one lost an error and gained none, the
program was written out and run alone. The structure test and `clippy`
were not run on each planting; the warnings of the build were read.
Where a spelling left a name unused (rows 32 and 44), that is its
spelling, not the breach. The machine was shared and loaded (a load of
20 to 50); one planting (row 9) made the suite about three times slower,
which is read as no finding.

## On the clean tree

No program the text refuses was found that the clean tree accepts. Where
reading showed a fact the checker states and no rule derives, the
program that would show it wrong was written and run on the clean tree:

- **Rows 41 and 42, a binding that leans on a member not decided yet.**
  The checker sets each such binding aside (`decided_late`) at three
  sites, and the program of row 41 is accepted where it does not. The
  same two calls of an action, compared in a proof, were written as a
  binding with a declared type, a tuple taken apart, two `mutable`
  writes, a tuple's two fields, two blocks, two `match`es and a call of
  a function of the block around each: each is LUS2001 on the clean
  tree, as `language/theory.md`, Rules, rule 6, says ("two calls of
  `memory.allocate` give two addresses"). Written in the proof directly,
  each call is LUS4021.
- **Row 31, the mark of a local a lifted member closes over.** The
  checker states it (`local.rs`, `LocalMember::binder`): erased, or a
  key, or, for a former, none. A former is no value of the program. No
  program found.
- **Row 36, `constant`.** The checker states it only for a part
  `Typing::computed` walked: the keys a pattern names (`writes.rs`,
  `front::bound_constant`) and a constant of a sequence
  (`front.rs:244`). No program found.
- **Row 27, a function or a tuple written back where code runs.** No
  rule types it (`written_back`, `fitted_by_its_type`). Every site read
  hands a value a rule made at that type, and the sites that build from
  it (`called.rs`, `constructed`) compare what they built with the type
  expected after. No program found.

## The entry points

What the checker crates reach of this ground: what is public on the
layers of the rules for an unknown and for a term a proposer writes,
what `luminus_rules` re-exports for them, and the checker's own table of
unknowns, which tells the rules what to do. 40 entry points.

An unknown made (`luminus_typing/src/writes.rs`, `entries.rs`;
`luminus_writer/src/writes.rs`; `luminus_work`):

1. `Typing::hole`, through `unify::unknown_at` (24 sites)
2. `Typing::found_value` and `FoundFor`, through `unify::found_at`
3. `Typing::type_hole`
4. `Typing::sequence_type`
5. `Writing::hole_of`
6. `Writing::walk_waits`
7. `Writing::unknown_read_here`
8. `Typing::take_kinds_waiting`, with `kind_asked` of the count
9. `Reads::take_made` and `Made`, `MadeAs`: the checker's table
   (`luminus_checker_state/src/unknowns.rs`, `UnknownEntry`), made in
   `checker::unknowns`
10. the table of the rules (`luminus_work/src/entries.rs`: `Entries`,
    `make`, `give_up`, `note_given`, `mark`, `back`, `settled`) and the
    writer's `kind_unknown`, `fill`, `find_kind`, `take_back`

An unknown given its value (`luminus_writer/src/writes.rs`, `proof.rs`;
`luminus_typing/src/entries.rs`):

11. `Writing::solve_to`, with its `Renaming`
12. `Writing::solve_to_spine`, with its type, spine and `Restricts`
13. `Writing::fill_unknown`
14. `Writing::given_for_solved`
15. `Writing::solve_proof`, with `ProofPart`, `ProofBinder`, `ProofStep`
16. `proof_binder`, `proof_name`, `over_variable`, `head_type`,
    `occurs_in`
17. `Typing::take_given`
18. `Check::give_entry`, `Showing`, `give_part`
19. the reads of a scope: `scope_depth`, `scope_local`, `scope_within`,
    `entry_environment`, `local_level`, `entry_type`

An unknown given up, and the end:

20. `Typing::give_up_entry`
21. `Typing::entry_given_up`
22. an unknown still open where a definition ends
    (`luminus_checker/src/ends.rs`, `finished`; `found_refused`;
    `Check::freeze`)
23. the comparisons owed: `take_owed`, `owed_asked`, `still_owed`, and
    the rules' own `owed_at_end`, `recheck_at_end`

A term a proposer writes (`luminus_typing/src/writes.rs`;
`luminus_writer/src/writes.rs`, `applied.rs`):

24. `Typing::written_back`
25. `Writing::written_typed`, `written_typed_naming`
26. `Writing::written_operand`
27. `Writing::written_signature`
28. `Writing::written_over_locals` and `ClosedBinder`
29. `Writing::with_its_type`
30. `Writing::constructor_fields`
31. `Writing::applied`, `Callee`, `tuple_at`, `give_fitted`, and
    `Fitted`

What is bound in front and decided late (`luminus_writer/src/writes.rs`):

32. `Writing::bind_in_front`
33. `Writing::reserve`, `settle_reserved`, `Reserved`
34. `Writing::decide_late`
35. `Writing::settle_late`, `Late`, and `Typing::leaned_decided_as`

Attempts:

36. `Typing::checkpoint`, `rollback`, `commit`, and the checker's
    `attempt`, `begin_attempt`, `keep`, `give_up`
    (`luminus_checker_state/src/checker.rs`)
37. what an attempt made, where it touches an unknown (`InAttempt`,
    `Typed::attempt`, `alive`)
38. `ErrorsSaid::mark`, `back`

The checker's side (`luminus_checker_state/src/unknowns.rs`,
`luminus_checker_asking/src/unify.rs`):

39. the role of an unknown (`Purpose`) and what it lets unification
    solve (`solved_with`)
40. the checker's copy of the refinement of an entry
    (`UnknownEntry::refined`)

## The rows

One row for each obligation: 52 rows over the 40 entry points. 38 rows
were tried, each by a planting; 14 were not, each with why (the last
section). Of the 38: compile 4, lint 0, every build 9, debug 0, nothing
25. Of the 25: 7 accepted a program the text refuses, 15 told the
program otherwise, 3 changed nothing that was said, and none was not
reached.

The seven grounds of the task, by row: an unknown made, rows 1 to 10;
an unknown given, rows 11 to 22; given up and the end, rows 23 to 26
and 44; a term a proposer writes, rows 27 to 35; bound in front and
decided late, rows 36 to 44; attempts, rows 45 to 49; the checker's
side, rows 9 and 50 to 52.

Paths below are under `compiler/crates/`.

| # | Entry | What the driver must do | Stated where | The planting | What happened |
|---|---|---|---|---|---|
| 1 | 1 | Make a hole at the type the rule asked | `writes.rs` (typing), `hole`: the `Expected` is the driver's choice among those it holds | `luminus_checker_asking/src/unify.rs`, `unknown_at`: `check.type_hole()` for `check.hole(expected)` | **nothing, told otherwise**: LUS2001 at `library/memory.lus:1084` and `usage/no_branch_after_a_value_that_ended.lus:32`, LUS9003 at `ghost_match_runs.lus:48` and `elaboration/field_writes.lus:32`. The rule that takes the part compares its type with the type it asks |
| 3 | 2 | Make the unknown of what the source leaves out with `found_value`, which owes that no value of the program fills it | `writes.rs` (typing), `found_value`; `language/syntax.md`, Application, What is left out | `unify.rs`, `found_at`: `check.hole(expected)` for `check.found_value(expected, found)` | **nothing, accepted**: `found` below. `elaboration/found_where_it_runs.lus` loses five errors (LUS2008 three times, LUS2021 twice) and gains one LUS2002; `call_errors.lus` and `usage/no_value.lus` say LUS2002 for LUS2008 |
| 4 | 2 | Say what the source left out: a `_` written, or a binder left out | `luminus_count/src/log.rs`, `FoundFor` | `luminus_checker/src/call.rs:443`: `FoundFor::LeftOut` for `Hole` | **nothing, told otherwise**: LUS2021 said LUS2008 at four places of `call_errors.lus` and `found_where_it_runs.lus` |
| 6 | 6 | Stand for a part whose walk waits with `walk_waits`, which marks what the part will hold pending | `luminus_writer/src/writes.rs`, `walk_waits` | `luminus_checker_tokens/src/checked.rs`, `placeholder_at`: `check.hole(expected)` | **nothing, no change** over the whole suite |
| 7 | 7 | Read an unknown only in its own scope | `writes.rs` (writer), `unknown_read_here` ("made in the scope now") | `luminus_checker_tokens/src/stages.rs`, `default`: `in_own_scope` left out around `unknown_read_here` | **every build**: the `assert!` at `luminus_terms/src/builder.rs:836`, "an unknown is mentioned under the binders it was made under", a panic, the library first |
| 8 | 8 | Take the questions of a kind that wait, and ask each again once what it waits on is given | `entries.rs` (typing), `take_kinds_waiting` | `luminus_checker_state/src/unknowns.rs`, `told`: taken and dropped | **nothing, told otherwise**: the library refused (LUS1015 at `prelude.lus:2645`, `fixed_integers.lus:427`), LUS2002 in `usage/kinds.lus` and `kind_found_after_its_meeting.lus`. As `count-protocol.md` row 19 |
| 9 | 9, 40 | Keep beside each entry made what the rules made it under | `luminus_checker_state/src/checker.rs`, `unknowns`: `refined: made.refined` | `refined: None` | **nothing, told otherwise**: the library refused (LUS2001 at `memory.lus:389`, `prelude.lus:1294`, `rationals.lus:175`), 122 errors more; 11 lost, each with another in its file |
| 10 | 10 | Reach the table and the writer only through a rule | `luminus_work/src/for_rules.rs`, `WorkForRules`; `Check::writer` lends `&Writer` | `check.entries_mut().give_up(u)`, `check.writer().take_back(u)`, `use luminus_work::for_rules::WorkForRules` in `unify.rs` | **compile**: E0599 (the trait is not in scope), E0596 (a shared reference), E0433 (no dependency on `luminus_work`) |
| 11 | 11 | Solve an unknown to a value that does not hold it | `writes.rs` (writer), `solve_to`; `quote.rs`, `Escape::Occurs` | `unify.rs`, `solved_with`: `solve_to(unknown, flexible, None)`, the unknown to itself | **nothing, told otherwise**: quote escapes `Occurs` and the pair waits; the library's blocks fail (LUS2002 at `prelude.lus:123`, `bytes.lus:388`) and every program with them |
| 12 | 11, 19 | Solve an unknown read in another environment through the renaming that inverts it | `writes.rs` (writer), `solve_to`'s `renaming` | `unify.rs`: `solve_to(unknown, other, None)` where the environments differ | **nothing, told otherwise**: 15 folders differ; valid programs and the library refused (LUS1015, LUS3005, LUS1004, LUS2002); each error lost has another in its place |
| 13 | 12 | Give `solve_to_spine` the type of the unknown | `writes.rs` (writer), `solve_to_spine` (`type_`) | `unify.rs`: the type of the value for the type of the unknown | **nothing, told otherwise**: LUS2010 in 13 programs and at `threads.lus:244`, LUS5005 and LUS3001 replaced, a LUS7001 of `operators/unapplied_with_a_linear_state.lus` among them |
| 15 | 13 | Fill an unknown with the part its walk gave only while it has no value | `writes.rs` (writer), `fill_unknown` | `luminus_checker/src/steps.rs`: `fill_unknown` where a comparison solved the placeholder meanwhile | **every build**: LUS9003 "gave an unknown a value it may not hold" (`Given::Twice`), four in `elaboration/numbers_that_wait.lus` |
| 17 | 14 | Give the part a walk gave for an unknown solved meanwhile to `given_for_solved`, which compares it with the solution and takes what it holds | `writes.rs` (writer), `given_for_solved` | `steps.rs`, `solved_meanwhile`: the part given up, the call left out | **every build**: LUS7001 `LeftOpen` four times in `numbers_that_wait.lus`: what the part held stays pending on the unknown. The comparison cannot be left out alone: it is inside the rule |
| 18 | 15 | Write the proof a decider found | `proof.rs`, `solve_proof` | `luminus_checker_search/src/deciders.rs`: the result of every proof the empty tuple | **nothing, told otherwise**: in `arithmetic/`, `propositions/`, `equality/` 369 errors more (248 LUS2001), the library refused; 54 lost, each with others in its file. The rules check the term against the hole (`check_term`), and a proof refused leaves it open |
| 20 | 17 | Take what the rules gave, and wake what waits on each | `entries.rs` (typing), `take_given` | `unknowns.rs`, `told`: taken and dropped | **nothing, told otherwise**: the library fails (LUS2002 at `prelude.lus:171`, `:2000`), 353 LUS2002 more; every program refused or not checked |
| 21 | 18 | Give an unknown its value only through a rule | `entries.rs` (typing), `give_entry` (`pub(crate)`, offered through `TypingForRules`) | `check.give_entry(unknown, .., Showing::of_type(..))` in `unify.rs` | **compile**: E0624, a private method. `Showing::of_type` is public and compiles from the checker: no public function takes a `Showing` |
| 23 | 20 | Give up only an entry no term holds | `entries.rs` (typing), `give_up_entry` | `ends.rs`, `finished`: every unknown open at the end of a definition given up in place of LUS2002 | **every build**: 17 programs lose 19 errors (18 LUS2002), each gains LUS9003 "the checker left a block it cannot freeze" (`FreezeError::Unsolved`) or another refusal |
| 24 | 21 | Fill no entry given up | `entries.rs` (typing), `entry_given_up` | `stages.rs`, two readers: `entry_given_up` read as false | **every build**: 216 LUS9003 (`Given::NotOpen`), `library/threads.lus` among them; 74 errors lost, each in a file that gains LUS9003 |
| 25 | 22 | Say each unknown still open where a definition ends | `ends.rs`, `finished` (LUS2002) | `unsolved.filter(\|_\| false)` | **every build**: the same 17 programs lose their LUS2002, each gains LUS9003 "the checker left a block it cannot freeze" |
| 26 | 23 | Ask again each comparison the rules owe, once what it waits on is given | `owed.rs`, `take_owed` | `unknowns.rs`, `told`: what `take_owed` gives dropped | **nothing, told otherwise**: 135 LUS2002 more, 18 LUS9003, 6 LUS2001; 8 programs lose an error and gain one. The end of the block asks every row still owed (`owed_at_end`) |
| 28 | 25, 26 | Write a value that stands where code runs as an operand (`written_operand`), counted where it stands, and only a type with `written_typed`, read where nothing is counted | `writes.rs` (writer), `written_operand`, `written_typed` | `luminus_checker_tokens/src/moves.rs`, `value_operand`: `written_typed(value)` | **nothing, accepted**: `kept` below; `traits/fractional_defined.lus:52` loses its LUS4001 |
| 29 | 25 | Name each local the type is written over at its own binder | `writes.rs` (writer), `written_typed_naming` | `luminus_checker/src/signatures.rs`, `Item::Closed`: the levels of the locals before reversed | **nothing, told otherwise**: no program of the suite reaches it with two locals before. `naming` below, valid, is LUS2001 "expected `U`, found `T`". The rules type the term written, so a wrong naming writes a wrong type, which its uses refuse |
| 30 | 27 | Read the type found of a definition as the signature it awaits | `writes.rs` (writer), `written_signature` | `luminus_checker/src/definition.rs`, the type found of a definition with no declared type: `written_typed(found)` | **nothing, no change** over the whole suite |
| 31 | 28 | State the mark of each local a lifted member closes over: a key a key, any other erased | `quote.rs`, `ClosedBinder` (public fields); `luminus_checker/src/local.rs`, `binder`; `language/values.md`, Constants and keys | `binder`: no mark for a local that is no key | **nothing, accepted**: `closed` below; `constants/keys_errors.lus:41` loses its LUS4001, the only difference of the suite |
| 32 | 28 | As 31, the key | as 31 | `binder`: every local a key | **nothing, told otherwise**: `keys_errors.lus:41` LUS4001 becomes LUS2030 at `:42` |
| 36 | 32 | State `constant` only of a part the checker computed | `writes.rs` (writer), `bind_in_front` ("A `constant` is a part the checker computed"); `luminus_count/src/log.rs`, `bound_constant` | `luminus_checker_tokens/src/in_front.rs`, `bound_local` and `bound`: `constant` true | **nothing, accepted**: `uneven` below; `usage/count_errors.lus:25` loses its LUS4001. Elsewhere LUS9003, in 25 programs of `usage/`, `tokens/`, `memory/`, `constants/`, `actions/` |
| 38 | 33 | Settle a reservation once | `writes.rs` (writer), `Reserved` | `reservation.reserved.clone()` in `front.rs`, `settle` | **compile**: E0599, `Reserved` is not `Clone` |
| 41 | 34 | Set aside the value of every binding that leans on a member not decided yet | `writes.rs` (writer), `decide_late` ("so no rule opens the value meanwhile") | `luminus_checker/src/statements.rs:962`: `decided_late` left out | **nothing, accepted**: `late` below; `actions/errors.lus:82` loses its LUS2001. Left out at `in_front.rs:409` alone: no change over the suite |
| 42 | 35 | Settle each binding set aside by the acts the block states | `writes.rs` (writer), `settle_late(late, acts)`; `luminus_checker_asking/src/actions.rs`, `settle` | `settle_late(late, &vec![false; acts.len()])` | **nothing, accepted**: `late` below, as row 41. The acts stated to the rules (`state_acts`) are judged against the reasons where the block ends; those handed to `settle_late` are not |
| 43 | 35 | Settle each binding set aside once | `writes.rs` (writer), `Late` | `settle_late(late, ..)` twice | **compile**: E0382 |
| 44 | 35, 22 | Settle every binding set aside | as 43 | `actions.rs`: the `Late` dropped | **every build** where its block stands: LUS9003 "left an unknown open in a block that stands" (`actions/definitions.lus:71`, `NotFrozen::Open`); two valid statements of that file LUS2001 (`:58`, `:126`) |
| 45 | 36 | Give up an attempt with what the checker and the rules did in it | `checker.rs`, `give_up` | `give_up` calls `keep` | **nothing, told otherwise**: 93 errors lost, each file gains another; 175 LUS2002, 47 LUS9003, 18 LUS2001 more |
| 46 | 36 | As 45, the rules' checkpoint with the checker's | `checker.rs`, `give_up` | `commit` for `rollback`, the checker taking back its own | **nothing, told otherwise**: as 45 |
| 48 | 37 | Use no unknown made in an attempt given up | `luminus_work/src/layer.rs`, `Attempts`; `Entries::back` | `unify.rs`, `unknown_at`: the hole made inside an attempt given up at once | **every build**: LUS9003 "gave a rule a part walked in another place" (`Misplaced`, `alive`) in six places of `usage/`, `elaboration/`, and one LUS1004 |
| 49 | 38 | Take back the errors said only with the attempt that said them | `ends.rs`, `ErrorsSaid::back` ("which an attempt given up took back") | `definition.rs`, `check_block`: a mark taken when the note is lent, and `run.errors_said.back(mark)` before `admit` | **nothing, accepted**: `cross` below. 12 blocks of the suite are admitted after an error (`externals/c_crossing.lus` 2, `variadic.lus` 4, `vectors.lus` 5, one of `elaboration/`); each is a block the checker said LUS6010, LUS6013, LUS6015 or an attribute's error of, with no statement failed |
| 50 | 39 | Leave a token to the search | `unify.rs`, `solved_with` ("a token is found by the search alone") | `Purpose::Token { .. } if true => false` | **nothing, no change** over the whole suite |
| 51 | 39 | Leave the value of a binding decided late to the end of the block | as 50 | `Purpose::Late => false` | **every build**: LUS9003 "gave an unknown a value it may not hold" (`Given::Twice`) twice in `actions/definitions.lus`, and at `actions/errors.lus:81` in place of its LUS2001: `settle_late` gives the entry a second value |
| 52 | 40 | Solve no unknown with what only a branch entered since knows | `unify.rs`, `solved_with`, read from the checker's copy (`entry.refined`) | the test made false | **nothing, told otherwise**: `matching/refinement_errors.lus:13` LUS2002 becomes LUS2001 at `:15`, the only difference of the suite. The rules check a solution under the entry's own refinement (`give_entry`, `refined_as`) |

The rows not tried (2, 5, 14, 16, 19, 22, 27, 33, 34, 35, 37, 39, 40,
47) are in the last section.

### The programs accepted

Each passes with exit 0 under its planting, and is refused on the clean
tree with the code given, on `0d9ad6f81` and on `01b98eb6d`.

Row 49, the note of the errors wound back to the start of the block
(LUS6010, `language/compilation.md`, Declared functions; and
`language/errors.md`, What a run reports):

```
// app/c.lus
public external takes_array: function (a: Array(u8, 4)) -> u8;

// main.lus, checked with --root app=app
(takes_array) = app.c;
first = function (a: Array(u8, 4)) -> u8 { takes_array(a) };
```

Nothing is said: the block of `app.c` is admitted, so no failure is
reached, and its error is never reported.

Row 28, an operand of a move written where nothing is counted (LUS4001,
`content` is erased and used where a value must exist):

```
(Pointer, Part, Fractional) = std.memory;
external Kept: function (T: Type, at: Pointer(T), content: Content(T), part: Part) -> tracked Type;
#[instance]
external fractional_of_kept: tracked function (T: Type, at: Pointer(T), content: Content(T))
    -> Fractional(function (part) { Kept(T, at, content, part = part) });
kept_joined = function (T: Type, at: Pointer(T), content: ghost Content(T), l: Kept(T, at, content, part = 1/2), r: Kept(T, at, content, part = 1/2))
    -> (kept: Kept(T, at, content, part = 1)) {
    (kept = _)
};
```

Rows 41 and 42, two calls of an action taken as one (LUS2001,
`language/theory.md`, Rules, rule 6):

```
Word = free type { Of(bits: u64) };
Resource = linear type { Of(bits: u64) };
Same = ghost type (left: Word, right: Word) { Refl };
external make: function (word: Word) -> Resource;
external eat: function (resource: Resource) -> Word;
external reflexive: function (word: ghost Word) -> Same(word, word);
count: function (n: u64, word: Word) -> Word;
count = function (n: u64, word: Word) -> Word {
    match 0 < n {
        .No { eat(resource = make(word)) }
        .Yes {
            m = n - 1;
            rest = count(n = m, word);
            other = count(n = m, word);
            proof: Same(rest, other) = reflexive(rest);
            rest
        }
    }
};
```

Row 36, a `match` bound in front stated a constant (LUS4001, the token
the `match` gives is left unused on a path):

```
external Token: tracked Type;
Choice = free type { Left, Right };
uneven = function (choice: Choice, token: Token, other: Token) -> Token {
    match choice {
        .Left { token }
        .Right { other }
    }
};
```

Row 31, a lifted member that takes a local of the program around it
(LUS4001, `language/values.md`, Constants and keys: "a key stays a key,
and any other becomes an erased binder"):

```
Flag = free type { Yes, No };
choose = function (flag: constant Flag, a: Flag, b: Flag) -> Flag {
    match flag {
        .Yes { a }
        .No { b }
    }
};
erased = function (x: Flag) -> Flag {
    f = function (flag: constant Flag) -> Flag { choose(flag, a = x, b = .Yes) };
    f(flag = .Yes)
};
```

Row 3, a binder that runs found by unification (LUS2008,
`language/syntax.md`, Application, What is left out):

```
Same = type (T: Type, x: T) { Yes };
pick = function (x: u64, s: Same(u64, x)) -> u64 { x };
fixed_after = function () -> u64 {
    pick(s = Same(u64, 5).Yes)
};
```

Row 29 refuses a valid program under its planting; its program, for
the record, accepted on the clean tree:

```
f = function (T: Type, U: Type, x: ghost T, y: ghost U) -> u64 {
    Box = type { Make(p: Equal(x, x), q: Equal(y, y)) };
    b: Box = .Make(p = .Reflexivity, q = .Reflexivity);
    0
};
```

## The fixes

The fixes the task names, and those of `luminus_writer/writes.rs` in the
record that touch this ground, the rows of their mistakes, and what
refuses the same mistake today.

| Fix | Rows | What it fixed | What refuses it today |
|---|---|---|---|
| `86794e450` (76) | 45, 48 | An unknown made inside an attempt survived it | The rules' checkpoint gives up the rows made since (`Entries::back`) and the checker's trail its entries (`Unknowns::give_up`), both in `give_up`. One used after: **every build**, `Misplaced` or `Given::NotOpen` (row 48) |
| `24ce7defa` (123) | 9, 25 | The end of a statement cut unknowns below an attempt's mark | The checker's own table: unknowns keep the floor of the innermost attempt. An unknown left unlooked at is open where its definition ends: LUS2002, or, unsaid, LUS9003 at the freeze (row 25). Not planted as such |
| `9fa869ebe` (135) | 45 | A decision's binders unified inside a decider's attempt were lost | The rules take back a solution with its attempt (`Entries::back`), so what the decider solved there is gone whatever the checker does after; keeping it is the checker's choice (row 45, told otherwise) |
| `e2be2e235` (150) | 46 | Unification's inversions were kept outside the attempt's trail | The checker's trail. The rules' checkpoint and the checker's are ended together in one function (`give_up`); ended apart, valid programs are refused (row 46). Not reachable as an acceptance |
| `2d56a85eb` (368) | 48 | A `Typed` made in an attempt given up could be taken | **every build**: `alive` (row 48) |
| `d18b9f9ad` (374) | 1, 48 | An `Expected` from an attempt given up could be read | **every build**: `asked_at`, as `alive`. Row 1 holds the driver's choice among live ones |
| `8eaaf19a8` (381) | 48 | Steps and sequences carried no attempt | **every build**: `InAttempt` (`count-protocol.md` row 8) |
| `7b94770c2` (389) | 47 | A checkpoint left open was committed where a statement stood | **every build**: `LeftOpen`, and an `assert!` of the checker's logs first (`count-protocol.md` row 38) |
| `6ad3d22c1` (56) | 28 | A value written back where nothing is counted was walked by the kernel, not the elaborator | There is no second walk. `written_typed` reads where nothing is counted, `written_operand` where the part stands; which one is used is the driver's choice, and the wrong one accepts (row 28) |
| `6df5fd598` (251) | 28 | The operands of a move were written as erased; the kernel, counting the finished term, refused | The same mistake, planted again, accepts `kept` above: with no second pass, nothing refuses it (row 28) |
| `9fe09d765` (305) | 27 | An operand that is a function was written back and inferred | `written_operand` checks a function or a tuple against the binder's type. `written_back` does not where code runs (row 27, not planted) |
| `9dfb9454e` (219) | 7, 12 | An unknown's environment did not hold the binders its depth counted | `entry_made` refuses an environment that does not hold the entry's depth (`Malformed`); an unknown read under other binders is an `assert!` of the builder (row 7) |
| `0314db3dd` (294) | 18 | A decided hole's binders had no mark | `closed_decided` writes each binder `ghost`, and the rules type the proof against the hole (row 18) |
| `98d012565` (192) | 18, 19 | A decided term in a branch of cases closed over the search's variables alone | The proof is typed where the hole stands; a variable named wrong is refused there (row 18) |

## What nothing refuses, ranked

First the rows that accept a program the text refuses, the most a
breach loses first; then those that only change what is said or change
nothing. For each, the smallest change of structure that makes the
breach impossible to write, and the call sites it touches, counted on
`01b98eb6d`.

1. **Row 49: the note of the errors said is wound back by any mark.**
   `ErrorsSaid::mark` and `back` are public, and a mark is a count: one
   taken where the note is lent and given back before `admit` makes the
   note say nothing, and every refusal that is only the checker's word
   is lost, the crossing to C and the attributes first. This is the
   seam the admission's row 38 closed, opened again one level down.
   Change: a mark of the note is made only with a checkpoint
   (`ErrorsSaid::mark(&Checkpoint)`), and `back` takes what only
   `Typing::rollback` gives (`RolledBack`, private fields, holding the
   serial of the checkpoint it ended), so the note goes back only where
   the check went back with it; a mark at the start of the block is
   then a checkpoint whose rollback takes back the whole block. Touches
   2 sites (`luminus_checker_state/src/checker.rs:1381`, `:1402`) and
   the order in `give_up` (rollback, then the note).
2. **Row 28: an operand written where nothing is counted.** Which of
   two writers reads a value back is the driver's choice, and the wrong
   one counts no use of what the value names. Change: `written_typed`,
   `written_typed_naming` and `written_signature` write a type, as their
   names say: each asks that what they type is a type (`is_sort` of the
   type found), so a value that is no type cannot be written through
   them and goes through `written_operand`. Touches the rules alone; the
   98 sites of `written_typed` in the checker crates are what the suite
   then reads, and any that writes a value refuses.
3. **Rows 41 and 42: a binding that leans on a member not decided
   yet.** The driver sets its value aside (`decide_late`) and settles
   it with the acts it hands in (`settle_late`); either one left out or
   wrong lets two calls of an action be one value. Change: the rule of a
   binding sets the value aside itself where its verdict leans
   (`Valued::bound`, `bind_in_front`, `settle_reserved`), keeps the
   `Late` on the check, and `block_ends` settles each from the acts the
   block stated (`state_acts`), so neither the `Late` nor the acts pass
   through the driver; the rules tell the checker the role of the
   unknown with the entry made (`MadeAs::Late`). Touches 3 sites of
   `decided_late` (`statements.rs:962`, `front.rs:284`,
   `in_front.rs:409`), the marking of the role (`in_front.rs:416`) and
   1 of `settle_late` (`actions.rs:90`).
4. **Row 36: `constant` is a boolean of the driver.** Stated of any
   part, the name it binds is a constant of the count (`Origin::Constant`)
   and its uses are not counted; most places refuse later (LUS9003), a
   `match` that gives a token does not. Change: a part `Typing::computed`
   walked carries that it was computed (a field of `Typed` only that
   rule sets), and `bind_in_front` reads it; the argument goes. Touches
   1 site of `bind_in_front` (`in_front.rs:398`) and the 6 that pass the
   boolean down (`front.rs:155`, `:209`, `:244`, `:264`;
   `in_front.rs:137`, `:367`).
5. **Row 31: the mark of a local a lifted member closes over.**
   `ClosedBinder` has public fields, and the rules write the binder at
   the mark the checker states. Change: `written_over_locals` takes the
   locals alone and writes each as a key where the count holds it a
   constant (its origin in the region) and erased otherwise, the rule of
   `language/values.md`; a former's are left with no mark as now, read
   from the member being a former. Touches 1 site (`functions.rs:150`)
   and `LocalMember::binder` (`local.rs:97`), which goes.
6. **Row 3: whether an unknown is what the source left out.** `hole`
   and `found_value` are both public, and only the second owes that no
   value of the program fills it. The rules cannot read the source.
   Change: one rule, the hole, owes `Found` wherever it stands where a
   value of the program is asked and its type is no token's (a token is
   the search's, `language/tokens.md`), and `found_value` goes; the
   `FoundFor` that words the refusal is the one datum the driver gives.
   Touches the 2 sites of `found_at` (`call.rs:444`, `called.rs:334`)
   and the 24 of `unknown_at`, of which those that make a hole where a
   value runs, a request for a token among them, are what a review of
   the change reads.

The rows that only change what is said, or change nothing that was
reached:

7. **Rows 1, 4, 8, 9, 11, 12, 13, 18, 20, 26, 29, 32, 45, 46, 52.**
   Each refuses valid programs or loses an error to another: a hole at
   another type, the kind of `_`, the kinds and the givens not woken,
   the checker's copy of the refinement, a solution that holds its
   unknown or is read through no renaming, the type of a spine, a proof
   the rules refuse, the owed rows not asked, a wrong naming, a local
   stated a key, an attempt kept, and the refinement test skipped. The
   rules check what is given (the type and scope in `give_entry`, the
   occurs test in quote, the proof in `solve_proof`) and ask every owed
   row at the end of the block. Rows 9 and 52 are the second copy of the
   refinement: the rules hold their own and check a solution under it,
   so the checker's copy steers the search and decides nothing. It can
   go: the rules' row is read through a read that makes nothing, which
   `Typing` does not offer yet (the rules read it as
   `Entries::refinement`), at the 1 site that reads the copy
   (`unify.rs:573`), and the field goes with its writer
   (`checker.rs:219`).
8. **Rows 6, 30, 50: no change.** What `walk_waits` marks pending, the
   signature a found definition awaits and the test that leaves a token
   to the search change nothing any program of the suite is told. Each
   is a path no program reaches with a value that matters, or one that
   cannot matter; a program for each is what would tell which.

## Not reached or not planted

- **Row 2 (entry 1): a hole where its term stands.** The scope of a hole
  is where the writer stands, and the `Typed` it gives carries that
  environment: a rule takes a part only in the position it was made in
  (`Misplaced`, `count-protocol.md` row 26). Not planted.
- **Row 5 (entries 3, 4, 5): `type_hole`, `sequence_type`, `hole_of`.**
  Each states nothing but where the writer stands (row 2); `hole_of`
  asks the value to be a type (`as_type`), and `sequence_type` reads the
  sequence's own expected type. Not planted.
- **Row 14 (entry 12): the spine and `Restricts`.** The spine is
  variables met once out of the scope (`unify.rs`, `spine`); a variable
  in the scope or met twice writes a function that the check of
  `give_entry` types, and the pairs it was solved from are asked again,
  which a wrong solution fails. `Restricts` chooses whether a deeper
  unknown is restricted to a new one, given by `give_entry` at its own
  type. Not planted.
- **Row 16 (entry 13): the part of the unknown's own walk.** The
  checker keeps each walk on the list of the unknown it waits on, and
  takes up only those; two waiting parts swapped would need two walks
  of one scope and type woken together. `fill_unknown` checks scope,
  refinement, attempt and type, not which walk. Not planted.
- **Row 19 (entry 16): the reads a proof is written from.**
  `over_variable`, `occurs_in`, `head_type` make no entry, and
  `proof_binder` makes a variable no term mentions until a proof names
  it; what they feed is typed against the hole (row 18). Not planted.
- **Row 22 (entry 19): the reads of a scope.** They steer the renaming
  and the spine (rows 12 to 14) and which entry the stages fill (row
  24, `entry_given_up`, planted). Not planted apart.
- **Row 27 (entry 24): a function or a tuple written back where code
  runs.** `written_back` types no value whose type is not on its head
  where code runs ("the value is one a rule walked where it stood"). No
  site was found that hands one a rule did not make at that type, and
  the sites that build from one compare the whole with the type
  expected after (On the clean tree). A planting would need a function
  value of another type at hand, which no site holds. Not planted.
- **Row 33 (entry 29): `with_its_type` given another part's `Began`.**
  `began_taken` refuses a `Began` that is not the innermost open
  (`count-protocol.md` row 39). Not planted.
- **Row 34 (entries 30, 31): `applied`, `tuple_at`, `give_fitted`,
  `constructor_fields`, `Callee::Typed`.** Each fits every value to its
  binder (`fitted_waiting`), a function or a tuple by writing it back
  and checking it; what they build ends in a term a rule types against
  a hole (`solve_proof`) or in `give_entry`'s check (`solve_to`). One
  gap read, not reached: a function type, a tuple type or an `Over`
  given to a binder whose type is any sort is fitted with no question
  of the sort's class or level (`applied.rs`, `fitted_waiting`). Not
  planted.
- **Row 35 (entry 31): `Fitted` taken without answering.** Its answer
  comes only from `answered` or `settled`, which ask the pairs again;
  `Fitted::new` is public but wraps only an answer the driver has. Not
  planted.
- **Row 37 (entry 32): `bind_in_front` given another part's `Began`.**
  `count-protocol.md` rows 6, 7 and 39.
- **Row 39 (entry 33): a reservation settled with another walk's gift.**
  One reservation and the gift of its walk meet in one function
  (`front::settle`); a `WalkGave` is spent once (`count-protocol.md`
  row 11). `settle_reserved` checks the gift's attempt, not whose walk
  it is. No second gift is at hand there. Not planted.
- **Row 40 (entry 33): every reservation settled.** `count-protocol.md`
  row 40: told otherwise, LUS2002. Not repeated.
- **Row 47 (entry 36): every checkpoint closed.** `count-protocol.md`
  row 38, and fix `7b94770c2`. The checker opens a checkpoint at one
  site only (`begin_attempt`). Not repeated.
- **`Showing::part` and `Showing::of_type`.** `give_entry` reads a part
  shown by its type, environment and refinement, not by its term being
  the value given: it trusts its caller, which is only `solve_proof`,
  with the part it read of that term. No driver reaches it (row 21).
- **`leaned_decided_as`.** A read; no checker crate calls it.
- **The kinds of the builder.** `kind_unknown`, `find_kind` and
  `kind_found` are reached by the rules alone (row 10), and a kind left
  open is row 8.
