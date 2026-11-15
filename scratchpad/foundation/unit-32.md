# Unit 32: `Full` and `Filled`

## Where the rows stand on `main`

| Row | Program | Today |
|---|---|---|
| a6.11 | `a6/p2/full.lus` | LUS4005 at `in_hand`, `cell_of_list`, `read`, `split` |
| a6.12 | `a6/p2/filled.lus` | LUS4005 at `in_hand`; the rest passes (`tests/memory/filled.lus`) |
| a4.39 | `a4/m2/in_hand.lus` | LUS4005 at every line |
| fault | `a6/p2/defect_full_term.lus` | LUS9003 |
| #965 | `full_without_array.lus` | LUS4005: `Option(u64)` holds no array |
| #965 | `full_by_the_type.lus` | passes |
| #965 | `filled_slice_kernel.lus` | LUS7001, `NotRefuted` |
| unit 13 | `a4/m2/paths.lus:10` | LUS4005: the fact `FilledCells(cells)` is not found |

Three rows write the hole as the result of a function whose result is a
proof: `in_hand = function (a: Array(u64, 3)) -> Filled(a) { _ }`. Such
a function is erased (`theory.md`, Three kinds of function: its result
is of class `ghost` and no binder is used once), so `a` is held `ghost`
and is not in hand. `tests/memory/filled.lus` (`not_in_hand`) already
says so. The rows go into `tests/` with the hole in a body that runs:
`function (a: Array(u64, 3)) -> u64 { f: Filled(a) = _; 0 }`, and the
program as the audit wrote it stands beside it, marked LUS4005 with the
reason in a comment. Written
so, a parameter and a local are in hand today; a field (`b.cells`) and a
tuple of values in hand are not.

## The one cause

The deciders of contents do not decide their goal: they decide the
scope.

- `contents::fact` reads `hypotheses_in_scope(own)`, never the goal's
  hypotheses: under a binder opened or in a branch of cases it sees
  neither.
- `contents::proved` and the `Solid` question make a hole where the walk
  stands (`quietly`), out of reach of the branch, and so does
  `Goal::sub` for `one_constructor` and `views.rs` (unit 24).
- `FilledCells` has no row in the table of deciders, so a hypothesis of
  it is not kept by its head (`unify.rs`, `answers`): the fact
  `FilledCells(cells)` of `paths.lus:10`, `full.lus` and `read` is never
  found (unit 13).
- What a list of cells is filled by is a table of lemmas by role in the
  decider (`cells_filled`), and a lemma not in it, as
  `element_of_filled_contents_is_filled`, is never read.

Each is one place where a decider reads something other than its goal.
So the structure is: **a decider asks every question as a part of its
goal, and every lemma the library states of a goal is a rule of that
goal's head, read by the driver**.

## What is built

1. **Parts, never holes.** Every question a decider of contents asks
   (`Filled(v)`, `FilledCells(cells)`, `i < length(cells)`, `Solid(T)`)
   is `Goal::part`, and a fact is read from the goal's hypotheses
   (`Goal::facts_of_head`). `Goal::sub` is removed: `one_constructor` and
   `views.rs` decide their fields as parts. `contents::fact`,
   `contents::proved` go.
2. **`FilledCells` is a goal form**, with its row in `TABLE`. A
   hypothesis of it is then kept by its head and found, as `Filled`'s is.
3. **Rules of a goal.** A lemma whose type is a function to
   `Gives(G)`, `G` a call of a member, is a rule of the head of `G`: a
   goal that matches `G` is proved by the lemma, each binder `G` does
   not name a condition, decided as a part of the goal. The kernel reads
   it off the lemma's type as it reads `Computes` (`rules_in_force.rs`,
   `Rule::read`), into the tree of rules with a condition on that head,
   which conversion never reads; `rule_stands` asks of it what it asks
   of a rule with a condition. The driver asks the rules of the goal's
   head after its decider fails, by `Check::conditional_matches`, the
   one matcher; a condition neither proved nor refuted is a
   `Split::Condition` for cases, as in `conditional.rs`, whose walk of
   a lemma's telescope it shares. The kernel checks the lemma applied as
   any call.
   **Where the line is.** The library has one way to state each case:
   - a judgment *of a type* that the kernel reads by the walk of the
     type (`Objective`, `Splits`, `Capturable`, `Fractional`, the known
     `Judgment`s): an `#[instance]` at a former, its premises walked.
     The walk is the decision and the kernel runs it again; an instance
     says what the walk cannot see inside a declared former;
   - an equation of two values: `Computes`, a rule of computation;
   - any other goal (about a value, as `Filled(v)`, `FilledCells(c)`,
     `Full(c)`): `Gives`, keyed by the head of the goal and the patterns
     of its arguments.
   A `Gives` rule whose goal is a known judgment is LUS2051, so no goal
   is stated two ways. Where a decider and rules both could answer, the
   decider reads the type, then the value, then the driver asks the
   rules: `Filled` "by the type, then the value, then the rules".

   **Why a type of the library.** A rule is read off the type of its
   lemma, as a rule of computation is: `Rule::read` reads a frozen block
   and nothing else, so the kernel's tree and LUS2051 see the rule with
   no table beside the block, and a reader of the lemma sees it is a
   rule in what it states. A role names one member, and there are many
   rules. An attribute would be a second record beside the type, read by
   the elaborator alone, and could mark a lemma whose result has no goal
   shape, which would need its own error.
4. **The deciders read the type, then the value.**
   - `Filled(v)`: a fact; `Solid(T)` as a part at `v`; a type whose
     layout holds no array, `has_array(layout(T))` computed to `.No`, by
     `value_without_array_is_filled` (`full_without_array.lus`); an
     array as `FilledCells` of its cells, a part; a value in hand by
     `held`.
   - `FilledCells(cells)`: a fact; a list written out, read in a loop,
     each cell `.Initialized(x)` with `Filled(x)` a part; an array in
     hand by `held`.
   - `Full(content)`: `.Initialized(v)` is the constructor at `v` with
     `Filled(v)` a part.
   - Everything else is a rule of the library.
5. **A value in hand is one rule, in the kernel.** `Check::in_hand`
   takes a value, not a local: a name held in the program, a field in
   the program of one, a tuple or constructor whose fields in the
   program are in hand or integers (`memory.md`, Forgetting). `held`
   stands on such a value; the elaborator asks the same rule.
6. **The library.** `prepend`, `append`, `replicate`, `take`, `drop`,
   `update`, `contents_of_solid_type_are_filled`,
   `element_of_filled_contents_is_filled` and
   `content_of_filled_cells_is_full` state `Gives(...)`, and lose their
   roles. `language/theory.md` (Rules of computation) and
   `language/proofs.md` (Contents) say what a rule of a goal is.
7. **Unit 31's two.** A left side with `.Nil` at an argument named with
   no arguments is matched; unification opens `Computes` to `Equal`
   where the other side is an `Equal`, so the three `T = Content(Byte)`
   in `bytes.lus` go. Each is looked at for its cause first.
8. **The two faults.** `defect_full_term` (LUS9003) and
   `filled_slice_kernel` (LUS7001) are found at their cause; I expect
   both to be a part decided out of its goal's scope (item 1).

## How others do it, and what was chosen

- **Where the fact lives.** RefinedRust (`maybe_init T`, refined by an
  `option`; `Vec`'s buffer a list of options), VST (`Vundef` in the
  value, `data_at` against `data_at_`) and VeriFast (`points_to_(p,
  option)`) all keep "initialised" in the value, not in the permission.
  `Content(T)` and `Filled(v)` are that design; kept.
- **A value held by value is filled** is a typing invariant in RustBelt
  and RefinedRust, true only because the type tells `T` from
  `maybe_init T`. Here `held` reads that the value is in the program,
  and the type of an array in the program is a list of
  `.Initialized`: the same invariant, one rule in the kernel.
- **Lemmas over the operations of lists.** VST's `list_solve` (Wang and
  Appel, JAR 2023) is one rule per operation (`upd_Znth`, `sublist`,
  `++`, `Zrepeat`) with linear index side goals; RefinedRust left these
  side goals to the user. Lean's `aesop` and Isabelle's `intro` rules
  are the same as backward rules indexed by the head of the goal. Here
  each is a rule of the goal's head, matched by the kernel's tree, its
  side goals parts decided by the driver, linear arithmetic among them.
- **Dataflow** (rustc's `MaybeUninitializedPlaces` over move paths,
  Swift's DI with a bit vector per tuple element, JLS 16) costs a bit per
  place per point and tracks no array cell: rustc refuses a move out of
  `a[i]` (E0508). It answers less than a decider and cannot carry
  `update(cells, i, x)` with `i` open, so it is not used.
- **Cost.** A goal whose head has no rule costs O(1) more. Otherwise
  one walk of the head's tree, one conversion per candidate and one part
  per condition, each spending one question of the goal's budget; a
  set of rules that does not end reaches it (LUS9002). A list written
  out is a loop, not a nesting of parts.

## What it stands on (main)

- `deciders.rs`: `TABLE`, `Goal::part`, `proved`, `Split::Condition`.
- `conditional.rs`: the walk of a lemma's telescope and its conditions.
- kernel `computation.rs` (`conditional_matches`), `rules_in_force.rs`
  (`Rule::read`), `writer/rule_stands.rs`, `count.rs` (`in_hand`),
  `typing.rs` (`held_in_hand`).

## What others will call

- `Gives(G)`: a rule of any goal whose head the library defines; units
  20 (`Plain` beside `Filled`, settled with #1007), 38 and 48 state
  theirs so instead of a table in a decider.
- `Goal::part` is the one way a decider asks a question.
- `Check::in_hand(value)`, for unit 38 (a variant moved out whole).
